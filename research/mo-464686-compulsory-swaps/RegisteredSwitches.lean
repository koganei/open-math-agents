import GridCorrect
import SwitchCost
import OMAReductions.R_mo_464686_R1_H2_R1
namespace OrderedSwaps.Table
open OMA.S_mo_464686
theorem switches_obligation : OMA.R_mo_464686_R1_H2_R1.H3 := by
  refine ⟨write,?_,?_⟩
  · rintro g ⟨M,_⟩
    obtain ⟨R⟩ := writeM (e:=id) (w:=g) ⟨M⟩
    exact TM2Fin.finitize R
  · intro n T regular
    exact correct T regular
end OrderedSwaps.Table
