import Six29.Shell

namespace Six29
open Exact Matrix Shell

set_option maxHeartbeats 50000000
set_option maxRecDepth 10000

variable {X : Sq 29} {f : I → J}

def Q36 : Sq 6 :=
  !![172,216,301,301,308,128;
     216,18,378,378,-1386,414;
     301,378,-290,-1379,539,224;
     301,378,-1379,-290,539,224;
     308,-1386,539,539,-968,2002;
     128,414,224,224,2002,-158]

def D36 : Sq 6 :=
  !![-5,9,5,5,0,-5;
     0,14,-14,-14,0,14;
     0,0,0,0,0,0;
     0,0,0,0,0,0;
     0,0,0,0,0,0;
     0,0,0,0,0,0]

theorem cert36 : Certificate s36 C36 Q36 10890 := by
  unfold Certificate
  ext i j
  have tt : ∀ z : J × J,
    ((28:ℤ) • Q36 + C36 * diagonal s36 * Q36) z.1 z.2 =
      ((10890:ℤ) • C36) z.1 z.2 := by decide +kernel
  exact tt (i,j)

theorem reject36 (h : Model X f s36 C36) : False :=
  Shell.reject (D:=D36) h (by rfl) cert36 (by decide) (by decide +kernel) (by decide +kernel)

#print axioms reject36

def Q37 : Sq 6 :=
  !![181,434,236,429,484,385;
     434,-524,504,-1694,-1624,490;
     236,504,16,524,304,-1540;
     429,-1694,524,-539,-444,665;
     484,-1624,304,-444,-624,-1260;
     385,490,-1540,665,-1260,-675]

def D37 : Sq 6 :=
  !![-7,23,-12,17,12,-35;
     0,-6,36,-51,-36,105;
     0,0,0,0,0,0;
     0,0,0,0,0,0;
     0,0,0,0,0,0;
     0,0,0,0,0,0]

theorem cert37 : Certificate s37 C37 Q37 12800 := by
  unfold Certificate
  ext i j
  have tt : ∀ z : J × J,
    ((28:ℤ) • Q37 + C37 * diagonal s37 * Q37) z.1 z.2 =
      ((12800:ℤ) • C37) z.1 z.2 := by decide +kernel
  exact tt (i,j)

theorem reject37 (h : Model X f s37 C37) : False :=
  Shell.reject (D:=D37) h (by rfl) cert37 (by decide) (by decide +kernel) (by decide +kernel)

#print axioms reject37

def Q38 : Sq 6 :=
  !![181,236,434,429,385,484;
     236,16,504,524,-1540,304;
     434,504,-524,-1694,490,-1624;
     429,524,-1694,-539,665,-444;
     385,-1540,490,665,-675,-1260;
     484,304,-1624,-444,-1260,-624]

def D38 : Sq 6 :=
  !![7,12,-23,-17,35,-12;
     0,0,-36,0,0,0;
     0,0,6,51,-105,36;
     0,0,0,0,0,0;
     0,0,0,0,0,0;
     0,0,0,0,0,0]

theorem cert38 : Certificate s38 C38 Q38 12800 := by
  unfold Certificate
  ext i j
  have tt : ∀ z : J × J,
    ((28:ℤ) • Q38 + C38 * diagonal s38 * Q38) z.1 z.2 =
      ((12800:ℤ) • C38) z.1 z.2 := by decide +kernel
  exact tt (i,j)

theorem reject38 (h : Model X f s38 C38) : False :=
  Shell.reject (D:=D38) h (by rfl) cert38 (by decide) (by decide +kernel) (by decide +kernel)

#print axioms reject38

def Q39 : Sq 6 :=
  !![1551,2102,3332,2979,3857,3530;
     2102,329,4039,3833,-12411,2060;
     3332,4039,-4351,-13622,4949,-12915;
     2979,3833,-13622,-2859,5978,-2005;
     3857,-12411,4949,5978,-8251,-10290;
     3530,2060,-12915,-2005,-10290,-3475]

def D39 : Sq 6 :=
  !![0,2,4,-2,14,0;
     0,9,18,-9,63,0;
     0,0,0,0,0,0;
     0,0,0,0,0,0;
     0,0,0,0,0,0;
     0,0,0,0,0,0]

theorem cert39 : Certificate s39 C39 Q39 105625 := by
  unfold Certificate
  ext i j
  have tt : ∀ z : J × J,
    ((28:ℤ) • Q39 + C39 * diagonal s39 * Q39) z.1 z.2 =
      ((105625:ℤ) • C39) z.1 z.2 := by decide +kernel
  exact tt (i,j)

theorem reject39 (h : Model X f s39 C39) : False :=
  Shell.reject (D:=D39) h (by rfl) cert39 (by decide) (by decide +kernel) (by decide +kernel)

#print axioms reject39

def Q40 : Sq 6 :=
  !![1551,2102,2979,3332,3857,3530;
     2102,329,3833,4039,-12411,2060;
     2979,3833,-2859,-13622,5978,-2005;
     3332,4039,-13622,-4351,4949,-12915;
     3857,-12411,5978,4949,-8251,-10290;
     3530,2060,-2005,-12915,-10290,-3475]

def D40 : Sq 6 :=
  !![0,2,-2,4,14,0;
     0,9,-9,18,63,0;
     0,0,0,0,0,0;
     0,0,0,0,0,0;
     0,0,0,0,0,0;
     0,0,0,0,0,0]

theorem cert40 : Certificate s40 C40 Q40 105625 := by
  unfold Certificate
  ext i j
  have tt : ∀ z : J × J,
    ((28:ℤ) • Q40 + C40 * diagonal s40 * Q40) z.1 z.2 =
      ((105625:ℤ) • C40) z.1 z.2 := by decide +kernel
  exact tt (i,j)

theorem reject40 (h : Model X f s40 C40) : False :=
  Shell.reject (D:=D40) h (by rfl) cert40 (by decide) (by decide +kernel) (by decide +kernel)

#print axioms reject40

end Six29
