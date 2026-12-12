import EmitCost
import OMAReductions.R_mo_464686_R1
namespace OrderedSwaps.Cost
open OMA.S_mo_464686
theorem writer_obligation : OMA.R_mo_464686_R1.H3 := by
  refine ⟨write,?_,?_⟩
  · rintro g ⟨M,_⟩
    obtain ⟨R⟩ := writeMachine (e:=id) (w:=g) ⟨M⟩
    exact TM2Fin.finitize R
  · intro t ps valid _
    exact write_exact t ps valid
end OrderedSwaps.Cost

