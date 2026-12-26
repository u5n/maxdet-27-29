import Archive27.ReflectionTest

/-!
# A generator for the seventeen examples

The seed is obtained by orienting and reordering the ninth generator
in R. P. Brent's collection of order-27 ST-class representatives.
See examples.py for its exact normalization. Lean checks both Grams
and the orientation anew.
-/

namespace Archive27.Contrast.Switch

def seedBits : ℕ := 308100825245262878913555507267072455608295882258334447855983850406400097780511860746447608995589438228141313644061010097646616898245657744797632351426449460420249999777849341601770093924798425275757553547276104064758913
def seed := mat seedBits

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 16000 in
theorem seed_model : Model seed false :=
  model (by decide +kernel) (by decide +kernel) (by decide +kernel)

#print axioms seed_model

end Archive27.Contrast.Switch
