import Mathlib

/-!
# A prefix-universal infinite binary sequence

Source: https://mathoverflow.net/questions/455218
Asker: lyrically wicked. The earlier @Genbox translation checks three orders
of the source's displayed example. This construction treats every order.

The program below constructs the finite prefix and its infinite sequence. Each
large stage traverses only n-bit words with at least two ones. An explicit short
word every fifth stage supplies the omitted low-weight words. The cyclic-block
test uses the precise offsets for concatenated ordinary binary de Bruijn words
of successive orders, allowing any rotation. Failure at infinitely many such
blocks is an intrinsic distinction from that construction. The final bound
counts the available graph slots admitting a direct one-transition-per-edge
implementation with an indexed byte table.
-/

namespace OMA.BinaryTrail
open Finset Function

variable {E V : Type} [LinearOrder E] [DecidableEq V]
variable (src dst : E → V) (last : V → E)

def outgoing (A : Finset E) (u : V) := A.filter (fun e => src e=u)

def incoming (A : Finset E) (u : V) := A.filter (fun e => dst e=u)

def choose (A : Finset E) (u : V) (h : (outgoing src A u).Nonempty) :=
  let preferred := (outgoing src A u).erase (last u)
  if h' : preferred.Nonempty then preferred.min' h' else (outgoing src A u).min' h

def walk : ℕ → Finset E → V → List E
  | 0,_,_ => []
  | fuel+1,A,u =>
    if h : (outgoing src A u).Nonempty then
      let e := choose src last A u h
      e :: walk fuel (A.erase e) (dst e)
    else []

def indicator (v w : V) : ℕ := if v=w then 1 else 0

def balance (A : Finset E) (root u : V) : Prop :=
  ∀ v, (outgoing src A v).card + indicator v root = (incoming dst A v).card + indicator v u

def reserved (A : Finset E) := ∀ v, (outgoing src A v).Nonempty → last v ∈ outgoing src A v

def reaches (A : Finset E) (root : V) :=
  ∀ e ∈ A, ∃ n : ℕ, (fun v => dst (last v))^[n] (src e)=root

end OMA.BinaryTrail

namespace OMA.BinaryWindows
open Finset Function OMA.BinaryTrail

abbrev Word := List Bool

def words (n : ℕ) : Finset Word := univ.image (fun f : Fin n → Bool => List.ofFn f)

def heavy (n : ℕ) : Finset Word := (words n).filter (fun w => 2 ≤ w.count true)

def src (w : Word) := w.dropLast

def dst (w : Word) := w.tail

def last (v : Word) := v ++ [true]

def root (m : ℕ) : Word := List.replicate m true

def tour (m : ℕ) := walk src dst last (heavy (m+1)).card (heavy (m+1)) (root m)

end OMA.BinaryWindows

namespace OMA.BinaryWindows
open Finset OMA.BinaryTrail

def zeros (n : ℕ) : Word := List.replicate n false

def light (n : ℕ) := (words n).filter (fun w => w.count true ≤ 1)

def blanket (m : ℕ) : Word := zeros m ++ true :: zeros m

end OMA.BinaryWindows

namespace OMA.BinaryWindows
open Finset OMA.BinaryTrail List

def emit (es : List Word) := es.map (fun e => e.getLastD false)

def seed : Word := [false,false,true,true,true,false,true,true,false,false,false,true,false,false,false,false,false,true,true,false,true,false,true,false,false,true,false,true,true,true,true,true,false,false,true,true]

def frame (t : ℕ) : Word := if t%5=0 then blanket (t+10) ++ root (t+5) else [true]

def buffer : ℕ → Word
  | 0 => seed
  | t+1 => (buffer t ++ frame t) ++ emit (tour (t+5))

end OMA.BinaryWindows

namespace OMA.BinaryWindows
open List

def reserve (t : ℕ) : ℕ :=
  if t%5=0 then 2*t+19 else if t%5=1 then 0 else if t%5=2 then t+5
  else if t%5=3 then 2*t+8 else 2*t+11

/-- A prefix is extracted after logarithmically many stages. -/
def cutoff (m : ℕ) := if m≤36 then 0 else (m+1).log2-3

def first (m : ℕ) := (buffer (cutoff m)).take m

def sequence (i : ℕ) : Bool := ((buffer (cutoff (i+1)))[i]?).getD false

end OMA.BinaryWindows

namespace OMA.BinaryWindows
open List OMA.BinaryTrail Finset

def CyclicBlock (B : ℕ → Bool) (p : ℕ) : Prop :=
  ∀ i < 2^p, ∀ j < 2^p,
    (∀ r < p, B (2^p-2+(i+r)%2^p) = B (2^p-2+(j+r)%2^p)) → i=j

end OMA.BinaryWindows

namespace OMA.BinaryWindows
open Finset

/-- Full binary edge slots across all stages used to build the buffer. The byte-table
implementation uses one smaller vertex table at a time and one transition per tour edge. -/
def slots (t : ℕ) := ∑ r ∈ range t, 2^(r+6)

end OMA.BinaryWindows

namespace OMA.S_mo_455218
open OMA.BinaryWindows

theorem main :
    (∀ m, first m = List.ofFn (fun i : Fin m => sequence i.val)) ∧
    (∀ n : ℕ, 1 ≤ n → ∀ w : List Bool, w.length=n → w <:+: first (2^(n+1))) ∧
    sequence 0=false ∧ sequence 1=false ∧
    (∀ j : ℕ, ¬CyclicBlock sequence (5*j+5)) ∧
    (∀ m, slots (cutoff m) ≤ 8*(m+1)) := by
  sorry

end OMA.S_mo_455218
