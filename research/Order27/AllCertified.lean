import Order27.Bind00
import Order27.Bind01
import Order27.Bind02
import Order27.Bind03
import Order27.Bind04
import Order27.Bind05
import Order27.Bind06
import Order27.Bind07
import Order27.Bind08
import Order27.Bind09
import Order27.Bind10
import Order27.Bind11
import Order27.Bind12
import Order27.Bind13
import Order27.Bind14
import Order27.Bind15
import Order27.Bind16

namespace Order27.Four

theorem all_certified : ∀ k ∈ catalogue, Certified k := by
  simp only [catalogue,List.forall_mem_cons]
  exact ⟨label00_ok,
    label01_ok,
    label02_ok,
    label03_ok,
    label04_ok,
    label05_ok,
    label06_ok,
    label07_ok,
    label08_ok,
    label09_ok,
    label10_ok,
    label11_ok,
    label12_ok,
    label13_ok,
    label14_ok,
    label15_ok,
    label16_ok,
    label17_ok,
    label18_ok,
    label19_ok,
    label20_ok,
    label21_ok,
    label22_ok,
    label23_ok,
    label24_ok,
    label25_ok,
    label26_ok,
    label27_ok,
    label28_ok,
    label29_ok,
    label30_ok,
    label31_ok,
    label32_ok,
    label33_ok,
    label34_ok,
    label35_ok,
    label36_ok,
    label37_ok,
    label38_ok,
    label39_ok,
    label40_ok,
    label41_ok,
    label42_ok,
    label43_ok,
    label44_ok,
    label45_ok,
    label46_ok,
    label47_ok,
    label48_ok,
    label49_ok,
    label50_ok,
    label51_ok,
    label52_ok,
    label53_ok,
    label54_ok,
    label55_ok,
    label56_ok,
    label57_ok,
    label58_ok,
    label59_ok,
    label60_ok,
    label61_ok,
    label62_ok,
    label63_ok,
    label64_ok,
    label65_ok,
    label66_ok,
    label67_ok, by simp⟩

end Order27.Four
