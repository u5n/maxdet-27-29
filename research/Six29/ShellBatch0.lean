import Six29.Shell

namespace Six29
open Exact Matrix Shell

set_option maxHeartbeats 50000000
set_option maxRecDepth 10000

variable {X : Sq 29} {f : I → J}

def Q00 : Sq 6 :=
  !![1805,1957,1862,2660,2128,1653;
     1957,-7473,19012,-11277,-16709,11387;
     1862,19012,-6807,-7371,9478,-15288;
     2660,-11277,-7371,-5039,-2933,16597;
     2128,-16709,9478,-2933,-5641,20965;
     1653,11387,-15288,16597,20965,-8081]

def D00 : Sq 6 :=
  !![1,2,6,2,0,0;
     0,0,0,0,0,0;
     0,0,0,0,0,0;
     0,0,0,0,0,0;
     0,0,0,0,0,0;
     0,0,0,0,0,0]

theorem cert00 : Certificate s00 C00 Q00 104329 := by
  unfold Certificate
  ext i j
  have tt : ∀ z : J × J,
    ((28:ℤ) • Q00 + C00 * diagonal s00 * Q00) z.1 z.2 =
      ((104329:ℤ) • C00) z.1 z.2 := by decide +kernel
  exact tt (i,j)

theorem reject00 (h : Model X f s00 C00) : False :=
  Shell.reject (D:=D00) h (by rfl) cert00 (by decide) (by decide +kernel) (by decide +kernel)

#print axioms reject00

def Q01 : Sq 6 :=
  !![1805,1862,1957,2660,1653,2128;
     1862,-6807,19012,-7371,-15288,9478;
     1957,19012,-7473,-11277,11387,-16709;
     2660,-7371,-11277,-5039,16597,-2933;
     1653,-15288,11387,16597,-8081,20965;
     2128,9478,-16709,-2933,20965,-5641]

def D01 : Sq 6 :=
  !![1,6,2,2,0,0;
     0,0,0,0,0,0;
     0,0,0,0,0,0;
     0,0,0,0,0,0;
     0,0,0,0,0,0;
     0,0,0,0,0,0]

theorem cert01 : Certificate s01 C01 Q01 104329 := by
  unfold Certificate
  ext i j
  have tt : ∀ z : J × J,
    ((28:ℤ) • Q01 + C01 * diagonal s01 * Q01) z.1 z.2 =
      ((104329:ℤ) • C01) z.1 z.2 := by decide +kernel
  exact tt (i,j)

theorem reject01 (h : Model X f s01 C01) : False :=
  Shell.reject (D:=D01) h (by rfl) cert01 (by decide) (by decide +kernel) (by decide +kernel)

#print axioms reject01

def Q02 : Sq 6 :=
  !![270,378,378,280,224,154;
     378,-294,-2352,392,1274,1176;
     378,-2352,-1666,392,3675,3577;
     280,392,392,-294,-1813,2205;
     224,1274,3675,-1813,-1519,-3038;
     154,1176,3577,2205,-3038,-1617]

def D02 : Sq 6 :=
  !![1,0,0,0,0,0;
     0,0,0,0,0,0;
     0,0,0,0,0,0;
     0,0,0,0,0,0;
     0,0,0,0,0,0;
     0,0,0,0,0,0]

theorem cert02 : Certificate s02 C02 Q02 15778 := by
  unfold Certificate
  ext i j
  have tt : ∀ z : J × J,
    ((28:ℤ) • Q02 + C02 * diagonal s02 * Q02) z.1 z.2 =
      ((15778:ℤ) • C02) z.1 z.2 := by decide +kernel
  exact tt (i,j)

theorem reject02 (h : Model X f s02 C02) : False :=
  Shell.reject (D:=D02) h (by rfl) cert02 (by decide) (by decide +kernel) (by decide +kernel)

#print axioms reject02

def Q03 : Sq 6 :=
  !![400,940,840,620,860,340;
     940,-1711,-3626,-3423,-4459,1519;
     840,-3626,-1116,182,-3794,-2646;
     620,-3423,182,-1039,-987,4767;
     860,-4459,-3794,-987,-2071,4011;
     340,1519,-2646,4767,4011,-2351]

def D03 : Sq 6 :=
  !![0,-2,0,0,0,0;
     0,7,0,0,0,0;
     0,0,0,0,0,0;
     0,0,0,0,0,0;
     0,0,0,0,0,0;
     0,0,0,0,0,0]

theorem cert03 : Certificate s03 C03 Q03 25600 := by
  unfold Certificate
  ext i j
  have tt : ∀ z : J × J,
    ((28:ℤ) • Q03 + C03 * diagonal s03 * Q03) z.1 z.2 =
      ((25600:ℤ) • C03) z.1 z.2 := by decide +kernel
  exact tt (i,j)

theorem reject03 (h : Model X f s03 C03) : False :=
  Shell.reject (D:=D03) h (by rfl) cert03 (by decide) (by decide +kernel) (by decide +kernel)

#print axioms reject03

def Q04 : Sq 6 :=
  !![400,940,620,840,860,340;
     940,-1711,-3423,-3626,-4459,1519;
     620,-3423,-1039,182,-987,4767;
     840,-3626,182,-1116,-3794,-2646;
     860,-4459,-987,-3794,-2071,4011;
     340,1519,4767,-2646,4011,-2351]

def D04 : Sq 6 :=
  !![0,-2,0,0,0,0;
     0,7,0,0,0,0;
     0,0,0,0,0,0;
     0,0,0,0,0,0;
     0,0,0,0,0,0;
     0,0,0,0,0,0]

theorem cert04 : Certificate s04 C04 Q04 25600 := by
  unfold Certificate
  ext i j
  have tt : ∀ z : J × J,
    ((28:ℤ) • Q04 + C04 * diagonal s04 * Q04) z.1 z.2 =
      ((25600:ℤ) • C04) z.1 z.2 := by decide +kernel
  exact tt (i,j)

theorem reject04 (h : Model X f s04 C04) : False :=
  Shell.reject (D:=D04) h (by rfl) cert04 (by decide) (by decide +kernel) (by decide +kernel)

#print axioms reject04

def Q05 : Sq 6 :=
  !![1575,3429,3591,2898,3627,2403;
     3429,-4049,-13706,-12467,-4403,-133;
     3591,-13706,-9215,196,-31115,3647;
     2898,-12467,196,-2453,3010,-12523;
     3627,-4403,-31115,3010,-14153,4487;
     2403,-133,3647,-12523,4487,-1175]

def D05 : Sq 6 :=
  !![0,1,1,1,0,0;
     0,0,0,0,0,0;
     0,0,0,0,0,0;
     0,0,0,0,0,0;
     0,0,0,0,0,0;
     0,0,0,0,0,0]

theorem cert05 : Certificate s05 C05 Q05 103041 := by
  unfold Certificate
  ext i j
  have tt : ∀ z : J × J,
    ((28:ℤ) • Q05 + C05 * diagonal s05 * Q05) z.1 z.2 =
      ((103041:ℤ) • C05) z.1 z.2 := by decide +kernel
  exact tt (i,j)

theorem reject05 (h : Model X f s05 C05) : False :=
  Shell.reject (D:=D05) h (by rfl) cert05 (by decide) (by decide +kernel) (by decide +kernel)

#print axioms reject05

def Q06 : Sq 6 :=
  !![1575,3429,2898,3591,2403,3627;
     3429,-4049,-12467,-13706,-133,-4403;
     2898,-12467,-2453,196,-12523,3010;
     3591,-13706,196,-9215,3647,-31115;
     2403,-133,-12523,3647,-1175,4487;
     3627,-4403,3010,-31115,4487,-14153]

def D06 : Sq 6 :=
  !![0,1,1,1,0,0;
     0,0,0,0,0,0;
     0,0,0,0,0,0;
     0,0,0,0,0,0;
     0,0,0,0,0,0;
     0,0,0,0,0,0]

theorem cert06 : Certificate s06 C06 Q06 103041 := by
  unfold Certificate
  ext i j
  have tt : ∀ z : J × J,
    ((28:ℤ) • Q06 + C06 * diagonal s06 * Q06) z.1 z.2 =
      ((103041:ℤ) • C06) z.1 z.2 := by decide +kernel
  exact tt (i,j)

theorem reject06 (h : Model X f s06 C06) : False :=
  Shell.reject (D:=D06) h (by rfl) cert06 (by decide) (by decide +kernel) (by decide +kernel)

#print axioms reject06

def Q07 : Sq 6 :=
  !![1575,3591,3429,2898,3627,2403;
     3591,-9215,-13706,196,-31115,3647;
     3429,-13706,-4049,-12467,-4403,-133;
     2898,196,-12467,-2453,3010,-12523;
     3627,-31115,-4403,3010,-14153,4487;
     2403,3647,-133,-12523,4487,-1175]

def D07 : Sq 6 :=
  !![0,1,1,1,0,0;
     0,0,0,0,0,0;
     0,0,0,0,0,0;
     0,0,0,0,0,0;
     0,0,0,0,0,0;
     0,0,0,0,0,0]

theorem cert07 : Certificate s07 C07 Q07 103041 := by
  unfold Certificate
  ext i j
  have tt : ∀ z : J × J,
    ((28:ℤ) • Q07 + C07 * diagonal s07 * Q07) z.1 z.2 =
      ((103041:ℤ) • C07) z.1 z.2 := by decide +kernel
  exact tt (i,j)

theorem reject07 (h : Model X f s07 C07) : False :=
  Shell.reject (D:=D07) h (by rfl) cert07 (by decide) (by decide +kernel) (by decide +kernel)

#print axioms reject07

end Six29
