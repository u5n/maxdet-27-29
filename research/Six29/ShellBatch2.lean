import Six29.Shell

namespace Six29
open Exact Matrix Shell

set_option maxHeartbeats 50000000
set_option maxRecDepth 10000

variable {X : Sq 29} {f : I → J}

def Q16 : Sq 6 :=
  !![1269,1134,3384,3384,-8037,945;
     1134,-1179,3024,3024,-7182,16191;
     3384,3024,-2425,-13874,12915,2520;
     3384,3024,-13874,-2425,12915,2520;
     -8037,-7182,12915,12915,-17793,-5985;
     945,16191,2520,2520,-5985,-3681]

def D16 : Sq 6 :=
  !![2,1,-6,0,4,0;
     0,0,0,0,0,0;
     0,0,0,0,0,0;
     0,0,0,0,0,0;
     0,0,0,0,0,0;
     0,0,0,0,0,0]

theorem cert16 : Certificate s16 C16 Q16 103041 := by
  unfold Certificate
  ext i j
  have tt : ∀ z : J × J,
    ((28:ℤ) • Q16 + C16 * diagonal s16 * Q16) z.1 z.2 =
      ((103041:ℤ) • C16) z.1 z.2 := by decide +kernel
  exact tt (i,j)

theorem reject16 (h : Model X f s16 C16) : False :=
  Shell.reject (D:=D16) h (by rfl) cert16 (by decide) (by decide +kernel) (by decide +kernel)

#print axioms reject16

def Q17 : Sq 6 :=
  !![11583,16569,21420,21420,26019,8883;
     16569,-2079,11025,11025,-60858,-69678;
     21420,11025,-29323,-109466,-136269,63504;
     21420,11025,-109466,-29323,-136269,63504;
     26019,-60858,-136269,-136269,-142191,255339;
     8883,-69678,63504,63504,255339,-83979]

def D17 : Sq 6 :=
  !![2,14,7,0,0,0;
     0,0,0,0,0,0;
     0,0,0,0,0,0;
     0,0,0,0,0,0;
     0,0,0,0,0,0;
     0,0,0,0,0,0]

theorem cert17 : Certificate s17 C17 Q17 721287 := by
  unfold Certificate
  ext i j
  have tt : ∀ z : J × J,
    ((28:ℤ) • Q17 + C17 * diagonal s17 * Q17) z.1 z.2 =
      ((721287:ℤ) • C17) z.1 z.2 := by decide +kernel
  exact tt (i,j)

theorem reject17 (h : Model X f s17 C17) : False :=
  Shell.reject (D:=D17) h (by rfl) cert17 (by decide) (by decide +kernel) (by decide +kernel)

#print axioms reject17

def Q18 : Sq 6 :=
  !![1395,2205,1953,1953,2835,2835;
     2205,-2079,3087,3087,-14994,-14994;
     1953,3087,-1099,-10682,3969,3969;
     1953,3087,-10682,-1099,3969,3969;
     2835,-14994,3969,3969,-9695,-28861;
     2835,-14994,3969,3969,-28861,-9695]

def D18 : Sq 6 :=
  !![-2,7,0,0,0,0;
     0,0,0,0,0,0;
     0,0,0,0,0,0;
     0,0,0,0,0,0;
     0,0,0,0,0,0;
     0,0,0,0,0,0]

theorem cert18 : Certificate s18 C18 Q18 86247 := by
  unfold Certificate
  ext i j
  have tt : ∀ z : J × J,
    ((28:ℤ) • Q18 + C18 * diagonal s18 * Q18) z.1 z.2 =
      ((86247:ℤ) • C18) z.1 z.2 := by decide +kernel
  exact tt (i,j)

theorem reject18 (h : Model X f s18 C18) : False :=
  Shell.reject (D:=D18) h (by rfl) cert18 (by decide) (by decide +kernel) (by decide +kernel)

#print axioms reject18

def Q19 : Sq 6 :=
  !![2025,2205,2835,2835,2655,1395;
     2205,-2889,3087,3087,-15624,20034;
     2835,3087,-1321,-14546,3717,1953;
     2835,3087,-14546,-1321,3717,1953;
     2655,-15624,3717,3717,-1809,7119;
     1395,20034,1953,1953,7119,-4329]

def D19 : Sq 6 :=
  !![64,-1026,636,0,-56,0;
     0,483,0,0,0,0;
     0,0,0,0,0,0;
     0,0,0,0,0,0;
     0,0,0,0,0,0;
     0,0,0,0,0,0]

theorem cert19 : Certificate s19 C19 Q19 119025 := by
  unfold Certificate
  ext i j
  have tt : ∀ z : J × J,
    ((28:ℤ) • Q19 + C19 * diagonal s19 * Q19) z.1 z.2 =
      ((119025:ℤ) • C19) z.1 z.2 := by decide +kernel
  exact tt (i,j)

theorem reject19 (h : Model X f s19 C19) : False :=
  Shell.reject (D:=D19) h (by rfl) cert19 (by decide) (by decide +kernel) (by decide +kernel)

#print axioms reject19

def Q20 : Sq 6 :=
  !![12483,7749,22050,22050,22869,10269;
     7749,-30807,40131,40131,146412,123480;
     22050,40131,-29827,-112994,-137151,10584;
     22050,40131,-112994,-29827,-137151,10584;
     22869,146412,-137151,-137151,-97335,-18963;
     10269,123480,10584,10584,-18963,-25011]

def D20 : Sq 6 :=
  !![-2,7,0,0,0,0;
     0,0,0,0,0,0;
     0,0,0,0,0,0;
     0,0,0,0,0,0;
     0,0,0,0,0,0;
     0,0,0,0,0,0]

theorem cert20 : Certificate s20 C20 Q20 748503 := by
  unfold Certificate
  ext i j
  have tt : ∀ z : J × J,
    ((28:ℤ) • Q20 + C20 * diagonal s20 * Q20) z.1 z.2 =
      ((748503:ℤ) • C20) z.1 z.2 := by decide +kernel
  exact tt (i,j)

theorem reject20 (h : Model X f s20 C20) : False :=
  Shell.reject (D:=D20) h (by rfl) cert20 (by decide) (by decide +kernel) (by decide +kernel)

#print axioms reject20

def Q21 : Sq 6 :=
  !![768,1568,1792,2016,1680,784;
     1568,-1332,-7008,-6284,-970,2534;
     1792,-7008,-4352,-1696,-5680,9296;
     2016,-6284,-1696,-3508,-7190,-6342;
     1680,-970,-5680,-7190,-1725,-5285;
     784,2534,9296,-6342,-5285,-3533]

def D21 : Sq 6 :=
  !![-3,4,3,2,0,0;
     0,0,0,0,0,0;
     0,0,0,0,0,0;
     0,0,0,0,0,0;
     0,0,0,0,0,0;
     0,0,0,0,0,0]

theorem cert21 : Certificate s21 C21 Q21 51200 := by
  unfold Certificate
  ext i j
  have tt : ∀ z : J × J,
    ((28:ℤ) • Q21 + C21 * diagonal s21 * Q21) z.1 z.2 =
      ((51200:ℤ) • C21) z.1 z.2 := by decide +kernel
  exact tt (i,j)

theorem reject21 (h : Model X f s21 C21) : False :=
  Shell.reject (D:=D21) h (by rfl) cert21 (by decide) (by decide +kernel) (by decide +kernel)

#print axioms reject21

def Q22 : Sq 6 :=
  !![1661,3101,3214,3652,1880,1533;
     3101,-2859,-14476,-12768,3955,5978;
     3214,-14476,-8089,-2027,6245,21217;
     3652,-12768,-2027,-5261,2035,-11319;
     1880,3955,6245,2035,-225,-14735;
     1533,5978,21217,-11319,-14735,-8251]

def D22 : Sq 6 :=
  !![-3,4,3,2,0,0;
     0,0,0,0,0,0;
     0,0,0,0,0,0;
     0,0,0,0,0,0;
     0,0,0,0,0,0;
     0,0,0,0,0,0]

theorem cert22 : Certificate s22 C22 Q22 105625 := by
  unfold Certificate
  ext i j
  have tt : ∀ z : J × J,
    ((28:ℤ) • Q22 + C22 * diagonal s22 * Q22) z.1 z.2 =
      ((105625:ℤ) • C22) z.1 z.2 := by decide +kernel
  exact tt (i,j)

theorem reject22 (h : Model X f s22 C22) : False :=
  Shell.reject (D:=D22) h (by rfl) cert22 (by decide) (by decide +kernel) (by decide +kernel)

#print axioms reject22

def Q23 : Sq 6 :=
  !![1575,3591,2601,2898,2403,4455;
     3591,-9215,-13762,196,3647,-31059;
     2601,-13762,-1331,2954,3445,-4419;
     2898,196,2954,-2453,-12523,-12411;
     2403,3647,3445,-12523,-1175,909;
     4455,-31059,-4419,-12411,909,-16839]

def D23 : Sq 6 :=
  !![0,0,1,0,0,0;
     0,0,0,0,0,0;
     0,0,0,0,0,0;
     0,0,0,0,0,0;
     0,0,0,0,0,0;
     0,0,0,0,0,0]

theorem cert23 : Certificate s23 C23 Q23 103041 := by
  unfold Certificate
  ext i j
  have tt : ∀ z : J × J,
    ((28:ℤ) • Q23 + C23 * diagonal s23 * Q23) z.1 z.2 =
      ((103041:ℤ) • C23) z.1 z.2 := by decide +kernel
  exact tt (i,j)

theorem reject23 (h : Model X f s23 C23) : False :=
  Shell.reject (D:=D23) h (by rfl) cert23 (by decide) (by decide +kernel) (by decide +kernel)

#print axioms reject23

end Six29
