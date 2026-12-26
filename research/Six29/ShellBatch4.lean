import Six29.Shell

namespace Six29
open Exact Matrix Shell

set_option maxHeartbeats 50000000
set_option maxRecDepth 10000

variable {X : Sq 29} {f : I → J}

def Q31 : Sq 6 :=
  !![1595,3314,4011,3656,2394,1937;
     3314,-2683,-13993,-2176,3549,3821;
     4011,-13993,-5929,-13608,2695,4396;
     3656,-2176,-13608,-3903,-12089,1929;
     2394,3549,2695,-12089,-1225,-13244;
     1937,3821,4396,1929,-13244,45]

def D31 : Sq 6 :=
  !![-1,-1,2,0,7,0;
     0,0,0,0,0,0;
     0,0,0,0,0,0;
     0,0,0,0,0,0;
     0,0,0,0,0,0;
     0,0,0,0,0,0]

theorem cert31 : Certificate s31 C31 Q31 108241 := by
  unfold Certificate
  ext i j
  have tt : ∀ z : J × J,
    ((28:ℤ) • Q31 + C31 * diagonal s31 * Q31) z.1 z.2 =
      ((108241:ℤ) • C31) z.1 z.2 := by decide +kernel
  exact tt (i,j)

theorem reject31 (h : Model X f s31 C31) : False :=
  Shell.reject (D:=D31) h (by rfl) cert31 (by decide) (by decide +kernel) (by decide +kernel)

#print axioms reject31

def Q32 : Sq 6 :=
  !![172,301,301,216,308,260;
     301,-290,-1379,378,539,455;
     301,-1379,-290,378,539,455;
     216,378,378,18,-1386,-180;
     308,539,539,-1386,-968,-3080;
     260,455,455,-180,-3080,-620]

def D32 : Sq 6 :=
  !![-3187,-12070,-12070,-4232,-9196,-10920;
     0,15675,33231,-12749,14003,0;
     0,0,15675,-12749,14003,0;
     0,0,0,0,0,0;
     0,0,0,0,0,0;
     0,0,0,0,0,0]

theorem cert32 : Certificate s32 C32 Q32 10890 := by
  unfold Certificate
  ext i j
  have tt : ∀ z : J × J,
    ((28:ℤ) • Q32 + C32 * diagonal s32 * Q32) z.1 z.2 =
      ((10890:ℤ) • C32) z.1 z.2 := by decide +kernel
  exact tt (i,j)

theorem reject32 (h : Model X f s32 C32) : False :=
  Shell.reject (D:=D32) h (by rfl) cert32 (by decide) (by decide +kernel) (by decide +kernel)

#print axioms reject32

def Q33 : Sq 6 :=
  !![757,1743,1753,867,1643,770;
     1743,-2243,-6853,2233,-7343,3430;
     1753,-6853,-2163,2143,-2553,2730;
     867,2233,2143,-123,3133,-6930;
     1643,-7343,-2553,3133,-4043,10430;
     770,3430,2730,-6930,10430,-2700]

def D33 : Sq 6 :=
  !![-1,1,1,-1,1,0;
     0,0,0,0,0,0;
     0,0,0,0,0,0;
     0,0,0,0,0,0;
     0,0,0,0,0,0;
     0,0,0,0,0,0]

theorem cert33 : Certificate s33 C33 Q33 51200 := by
  unfold Certificate
  ext i j
  have tt : ∀ z : J × J,
    ((28:ℤ) • Q33 + C33 * diagonal s33 * Q33) z.1 z.2 =
      ((51200:ℤ) • C33) z.1 z.2 := by decide +kernel
  exact tt (i,j)

theorem reject33 (h : Model X f s33 C33) : False :=
  Shell.reject (D:=D33) h (by rfl) cert33 (by decide) (by decide +kernel) (by decide +kernel)

#print axioms reject33

def Q34 : Sq 6 :=
  !![1483,2088,3773,3100,4235,2495;
     2088,369,2394,3114,-12033,4833;
     3773,2394,-4853,-13027,-9653,-11648;
     3100,3114,-13027,-2483,98,-2497;
     4235,-12033,-9653,98,-10835,16366;
     2495,4833,-11648,-2497,16366,-4835]

def D34 : Sq 6 :=
  !![17,179,61,89,-56,97;
     0,90,610,890,-560,970;
     0,0,0,0,0,0;
     0,0,0,0,0,0;
     0,0,0,0,0,0;
     0,0,0,0,0,0]

theorem cert34 : Certificate s34 C34 Q34 103041 := by
  unfold Certificate
  ext i j
  have tt : ∀ z : J × J,
    ((28:ℤ) • Q34 + C34 * diagonal s34 * Q34) z.1 z.2 =
      ((103041:ℤ) • C34) z.1 z.2 := by decide +kernel
  exact tt (i,j)

theorem reject34 (h : Model X f s34 C34) : False :=
  Shell.reject (D:=D34) h (by rfl) cert34 (by decide) (by decide +kernel) (by decide +kernel)

#print axioms reject34

def Q35 : Sq 6 :=
  !![1483,2088,3100,3773,4235,2495;
     2088,369,3114,2394,-12033,4833;
     3100,3114,-2483,-13027,98,-2497;
     3773,2394,-13027,-4853,-9653,-11648;
     4235,-12033,98,-9653,-10835,16366;
     2495,4833,-2497,-11648,16366,-4835]

def D35 : Sq 6 :=
  !![17,179,89,61,-56,97;
     0,90,890,610,-560,970;
     0,0,0,0,0,0;
     0,0,0,0,0,0;
     0,0,0,0,0,0;
     0,0,0,0,0,0]

theorem cert35 : Certificate s35 C35 Q35 103041 := by
  unfold Certificate
  ext i j
  have tt : ∀ z : J × J,
    ((28:ℤ) • Q35 + C35 * diagonal s35 * Q35) z.1 z.2 =
      ((103041:ℤ) • C35) z.1 z.2 := by decide +kernel
  exact tt (i,j)

theorem reject35 (h : Model X f s35 C35) : False :=
  Shell.reject (D:=D35) h (by rfl) cert35 (by decide) (by decide +kernel) (by decide +kernel)

#print axioms reject35

end Six29
