import Six29.Shell

namespace Six29
open Exact Matrix Shell

set_option maxHeartbeats 50000000
set_option maxRecDepth 10000

variable {X : Sq 29} {f : I → J}

def Q24 : Sq 6 :=
  !![1575,3591,2601,2403,2898,4455;
     3591,-9215,-13762,3647,196,-31059;
     2601,-13762,-1331,3445,2954,-4419;
     2403,3647,3445,-1175,-12523,909;
     2898,196,2954,-12523,-2453,-12411;
     4455,-31059,-4419,909,-12411,-16839]

def D24 : Sq 6 :=
  !![0,0,1,0,0,0;
     0,0,0,0,0,0;
     0,0,0,0,0,0;
     0,0,0,0,0,0;
     0,0,0,0,0,0;
     0,0,0,0,0,0]

theorem cert24 : Certificate s24 C24 Q24 103041 := by
  unfold Certificate
  ext i j
  have tt : ∀ z : J × J,
    ((28:ℤ) • Q24 + C24 * diagonal s24 * Q24) z.1 z.2 =
      ((103041:ℤ) • C24) z.1 z.2 := by decide +kernel
  exact tt (i,j)

theorem reject24 (h : Model X f s24 C24) : False :=
  Shell.reject (D:=D24) h (by rfl) cert24 (by decide) (by decide +kernel) (by decide +kernel)

#print axioms reject24

def Q25 : Sq 6 :=
  !![1575,2898,2403,3591,2601,4455;
     2898,-2453,-12523,196,2954,-12411;
     2403,-12523,-1175,3647,3445,909;
     3591,196,3647,-9215,-13762,-31059;
     2601,2954,3445,-13762,-1331,-4419;
     4455,-12411,909,-31059,-4419,-16839]

def D25 : Sq 6 :=
  !![0,0,1,0,0,0;
     0,0,0,0,0,0;
     0,0,0,0,0,0;
     0,0,0,0,0,0;
     0,0,0,0,0,0;
     0,0,0,0,0,0]

theorem cert25 : Certificate s25 C25 Q25 103041 := by
  unfold Certificate
  ext i j
  have tt : ∀ z : J × J,
    ((28:ℤ) • Q25 + C25 * diagonal s25 * Q25) z.1 z.2 =
      ((103041:ℤ) • C25) z.1 z.2 := by decide +kernel
  exact tt (i,j)

theorem reject25 (h : Model X f s25 C25) : False :=
  Shell.reject (D:=D25) h (by rfl) cert25 (by decide) (by decide +kernel) (by decide +kernel)

#print axioms reject25

def Q26 : Sq 6 :=
  !![1575,2898,2403,2601,3591,4455;
     2898,-2453,-12523,2954,196,-12411;
     2403,-12523,-1175,3445,3647,909;
     2601,2954,3445,-1331,-13762,-4419;
     3591,196,3647,-13762,-9215,-31059;
     4455,-12411,909,-4419,-31059,-16839]

def D26 : Sq 6 :=
  !![0,0,1,0,0,0;
     0,0,0,0,0,0;
     0,0,0,0,0,0;
     0,0,0,0,0,0;
     0,0,0,0,0,0;
     0,0,0,0,0,0]

theorem cert26 : Certificate s26 C26 Q26 103041 := by
  unfold Certificate
  ext i j
  have tt : ∀ z : J × J,
    ((28:ℤ) • Q26 + C26 * diagonal s26 * Q26) z.1 z.2 =
      ((103041:ℤ) • C26) z.1 z.2 := by decide +kernel
  exact tt (i,j)

theorem reject26 (h : Model X f s26 C26) : False :=
  Shell.reject (D:=D26) h (by rfl) cert26 (by decide) (by decide +kernel) (by decide +kernel)

#print axioms reject26

def Q27 : Sq 6 :=
  !![1575,2601,3591,2898,2403,4455;
     2601,-1331,-13762,2954,3445,-4419;
     3591,-13762,-9215,196,3647,-31059;
     2898,2954,196,-2453,-12523,-12411;
     2403,3445,3647,-12523,-1175,909;
     4455,-4419,-31059,-12411,909,-16839]

def D27 : Sq 6 :=
  !![0,1,0,0,0,0;
     0,0,0,0,0,0;
     0,0,0,0,0,0;
     0,0,0,0,0,0;
     0,0,0,0,0,0;
     0,0,0,0,0,0]

theorem cert27 : Certificate s27 C27 Q27 103041 := by
  unfold Certificate
  ext i j
  have tt : ∀ z : J × J,
    ((28:ℤ) • Q27 + C27 * diagonal s27 * Q27) z.1 z.2 =
      ((103041:ℤ) • C27) z.1 z.2 := by decide +kernel
  exact tt (i,j)

theorem reject27 (h : Model X f s27 C27) : False :=
  Shell.reject (D:=D27) h (by rfl) cert27 (by decide) (by decide +kernel) (by decide +kernel)

#print axioms reject27

def Q28 : Sq 6 :=
  !![1575,2601,3591,2403,2898,4455;
     2601,-1331,-13762,3445,2954,-4419;
     3591,-13762,-9215,3647,196,-31059;
     2403,3445,3647,-1175,-12523,909;
     2898,2954,196,-12523,-2453,-12411;
     4455,-4419,-31059,909,-12411,-16839]

def D28 : Sq 6 :=
  !![0,1,0,0,0,0;
     0,0,0,0,0,0;
     0,0,0,0,0,0;
     0,0,0,0,0,0;
     0,0,0,0,0,0;
     0,0,0,0,0,0]

theorem cert28 : Certificate s28 C28 Q28 103041 := by
  unfold Certificate
  ext i j
  have tt : ∀ z : J × J,
    ((28:ℤ) • Q28 + C28 * diagonal s28 * Q28) z.1 z.2 =
      ((103041:ℤ) • C28) z.1 z.2 := by decide +kernel
  exact tt (i,j)

theorem reject28 (h : Model X f s28 C28) : False :=
  Shell.reject (D:=D28) h (by rfl) cert28 (by decide) (by decide +kernel) (by decide +kernel)

#print axioms reject28

def Q29 : Sq 6 :=
  !![1575,2403,2898,3591,2601,4455;
     2403,-1175,-12523,3647,3445,909;
     2898,-12523,-2453,196,2954,-12411;
     3591,3647,196,-9215,-13762,-31059;
     2601,3445,2954,-13762,-1331,-4419;
     4455,909,-12411,-31059,-4419,-16839]

def D29 : Sq 6 :=
  !![0,1,0,0,0,0;
     0,0,0,0,0,0;
     0,0,0,0,0,0;
     0,0,0,0,0,0;
     0,0,0,0,0,0;
     0,0,0,0,0,0]

theorem cert29 : Certificate s29 C29 Q29 103041 := by
  unfold Certificate
  ext i j
  have tt : ∀ z : J × J,
    ((28:ℤ) • Q29 + C29 * diagonal s29 * Q29) z.1 z.2 =
      ((103041:ℤ) • C29) z.1 z.2 := by decide +kernel
  exact tt (i,j)

theorem reject29 (h : Model X f s29 C29) : False :=
  Shell.reject (D:=D29) h (by rfl) cert29 (by decide) (by decide +kernel) (by decide +kernel)

#print axioms reject29

def Q30 : Sq 6 :=
  !![1575,2403,2898,2601,3591,4455;
     2403,-1175,-12523,3445,3647,909;
     2898,-12523,-2453,2954,196,-12411;
     2601,3445,2954,-1331,-13762,-4419;
     3591,3647,196,-13762,-9215,-31059;
     4455,909,-12411,-4419,-31059,-16839]

def D30 : Sq 6 :=
  !![0,1,0,0,0,0;
     0,0,0,0,0,0;
     0,0,0,0,0,0;
     0,0,0,0,0,0;
     0,0,0,0,0,0;
     0,0,0,0,0,0]

theorem cert30 : Certificate s30 C30 Q30 103041 := by
  unfold Certificate
  ext i j
  have tt : ∀ z : J × J,
    ((28:ℤ) • Q30 + C30 * diagonal s30 * Q30) z.1 z.2 =
      ((103041:ℤ) • C30) z.1 z.2 := by decide +kernel
  exact tt (i,j)

theorem reject30 (h : Model X f s30 C30) : False :=
  Shell.reject (D:=D30) h (by rfl) cert30 (by decide) (by decide +kernel) (by decide +kernel)

#print axioms reject30

end Six29
