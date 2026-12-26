import Six29.Shell

namespace Six29
open Exact Matrix Shell

set_option maxHeartbeats 50000000
set_option maxRecDepth 10000

variable {X : Sq 29} {f : I → J}

def Q08 : Sq 6 :=
  !![400,840,940,620,860,340;
     840,-1116,-3626,182,-3794,-2646;
     940,-3626,-1711,-3423,-4459,1519;
     620,182,-3423,-1039,-987,4767;
     860,-3794,-4459,-987,-2071,4011;
     340,-2646,1519,4767,4011,-2351]

def D08 : Sq 6 :=
  !![0,-2,0,0,0,0;
     0,7,0,0,0,0;
     0,0,0,0,0,0;
     0,0,0,0,0,0;
     0,0,0,0,0,0;
     0,0,0,0,0,0]

theorem cert08 : Certificate s08 C08 Q08 25600 := by
  unfold Certificate
  ext i j
  have tt : ∀ z : J × J,
    ((28:ℤ) • Q08 + C08 * diagonal s08 * Q08) z.1 z.2 =
      ((25600:ℤ) • C08) z.1 z.2 := by decide +kernel
  exact tt (i,j)

theorem reject08 (h : Model X f s08 C08) : False :=
  Shell.reject (D:=D08) h (by rfl) cert08 (by decide) (by decide +kernel) (by decide +kernel)

#print axioms reject08

def Q09 : Sq 6 :=
  !![1575,2898,3429,3591,2403,3627;
     2898,-2453,-12467,196,-12523,3010;
     3429,-12467,-4049,-13706,-133,-4403;
     3591,196,-13706,-9215,3647,-31115;
     2403,-12523,-133,3647,-1175,4487;
     3627,3010,-4403,-31115,4487,-14153]

def D09 : Sq 6 :=
  !![0,1,1,1,0,0;
     0,0,0,0,0,0;
     0,0,0,0,0,0;
     0,0,0,0,0,0;
     0,0,0,0,0,0;
     0,0,0,0,0,0]

theorem cert09 : Certificate s09 C09 Q09 103041 := by
  unfold Certificate
  ext i j
  have tt : ∀ z : J × J,
    ((28:ℤ) • Q09 + C09 * diagonal s09 * Q09) z.1 z.2 =
      ((103041:ℤ) • C09) z.1 z.2 := by decide +kernel
  exact tt (i,j)

theorem reject09 (h : Model X f s09 C09) : False :=
  Shell.reject (D:=D09) h (by rfl) cert09 (by decide) (by decide +kernel) (by decide +kernel)

#print axioms reject09

def Q10 : Sq 6 :=
  !![400,620,940,840,860,340;
     620,-1039,-3423,182,-987,4767;
     940,-3423,-1711,-3626,-4459,1519;
     840,182,-3626,-1116,-3794,-2646;
     860,-987,-4459,-3794,-2071,4011;
     340,4767,1519,-2646,4011,-2351]

def D10 : Sq 6 :=
  !![0,-2,0,0,0,0;
     0,7,0,0,0,0;
     0,0,0,0,0,0;
     0,0,0,0,0,0;
     0,0,0,0,0,0;
     0,0,0,0,0,0]

theorem cert10 : Certificate s10 C10 Q10 25600 := by
  unfold Certificate
  ext i j
  have tt : ∀ z : J × J,
    ((28:ℤ) • Q10 + C10 * diagonal s10 * Q10) z.1 z.2 =
      ((25600:ℤ) • C10) z.1 z.2 := by decide +kernel
  exact tt (i,j)

theorem reject10 (h : Model X f s10 C10) : False :=
  Shell.reject (D:=D10) h (by rfl) cert10 (by decide) (by decide +kernel) (by decide +kernel)

#print axioms reject10

def Q11 : Sq 6 :=
  !![1269,3384,3384,1134,-8037,945;
     3384,-2425,-13874,3024,12915,2520;
     3384,-13874,-2425,3024,12915,2520;
     1134,3024,3024,-1179,-7182,16191;
     -8037,12915,12915,-7182,-17793,-5985;
     945,2520,2520,16191,-5985,-3681]

def D11 : Sq 6 :=
  !![2,-6,0,1,4,0;
     0,0,0,0,0,0;
     0,0,0,0,0,0;
     0,0,0,0,0,0;
     0,0,0,0,0,0;
     0,0,0,0,0,0]

theorem cert11 : Certificate s11 C11 Q11 103041 := by
  unfold Certificate
  ext i j
  have tt : ∀ z : J × J,
    ((28:ℤ) • Q11 + C11 * diagonal s11 * Q11) z.1 z.2 =
      ((103041:ℤ) • C11) z.1 z.2 := by decide +kernel
  exact tt (i,j)

theorem reject11 (h : Model X f s11 C11) : False :=
  Shell.reject (D:=D11) h (by rfl) cert11 (by decide) (by decide +kernel) (by decide +kernel)

#print axioms reject11

def Q12 : Sq 6 :=
  !![11583,21420,21420,16569,26019,8883;
     21420,-29323,-109466,11025,-136269,63504;
     21420,-109466,-29323,11025,-136269,63504;
     16569,11025,11025,-2079,-60858,-69678;
     26019,-136269,-136269,-60858,-142191,255339;
     8883,63504,63504,-69678,255339,-83979]

def D12 : Sq 6 :=
  !![2,7,0,14,0,0;
     0,0,0,0,0,0;
     0,0,0,0,0,0;
     0,0,0,0,0,0;
     0,0,0,0,0,0;
     0,0,0,0,0,0]

theorem cert12 : Certificate s12 C12 Q12 721287 := by
  unfold Certificate
  ext i j
  have tt : ∀ z : J × J,
    ((28:ℤ) • Q12 + C12 * diagonal s12 * Q12) z.1 z.2 =
      ((721287:ℤ) • C12) z.1 z.2 := by decide +kernel
  exact tt (i,j)

theorem reject12 (h : Model X f s12 C12) : False :=
  Shell.reject (D:=D12) h (by rfl) cert12 (by decide) (by decide +kernel) (by decide +kernel)

#print axioms reject12

def Q13 : Sq 6 :=
  !![12483,22050,22050,7749,22869,10269;
     22050,-29827,-112994,40131,-137151,10584;
     22050,-112994,-29827,40131,-137151,10584;
     7749,40131,40131,-30807,146412,123480;
     22869,-137151,-137151,146412,-97335,-18963;
     10269,10584,10584,123480,-18963,-25011]

def D13 : Sq 6 :=
  !![-2,7,0,0,0,0;
     0,0,0,0,0,0;
     0,0,0,0,0,0;
     0,0,0,0,0,0;
     0,0,0,0,0,0;
     0,0,0,0,0,0]

theorem cert13 : Certificate s13 C13 Q13 748503 := by
  unfold Certificate
  ext i j
  have tt : ∀ z : J × J,
    ((28:ℤ) • Q13 + C13 * diagonal s13 * Q13) z.1 z.2 =
      ((748503:ℤ) • C13) z.1 z.2 := by decide +kernel
  exact tt (i,j)

theorem reject13 (h : Model X f s13 C13) : False :=
  Shell.reject (D:=D13) h (by rfl) cert13 (by decide) (by decide +kernel) (by decide +kernel)

#print axioms reject13

def Q14 : Sq 6 :=
  !![1395,1953,1953,2205,2835,2835;
     1953,-1099,-10682,3087,3969,3969;
     1953,-10682,-1099,3087,3969,3969;
     2205,3087,3087,-2079,-14994,-14994;
     2835,3969,3969,-14994,-9695,-28861;
     2835,3969,3969,-14994,-28861,-9695]

def D14 : Sq 6 :=
  !![-2,7,0,0,0,0;
     0,0,0,0,0,0;
     0,0,0,0,0,0;
     0,0,0,0,0,0;
     0,0,0,0,0,0;
     0,0,0,0,0,0]

theorem cert14 : Certificate s14 C14 Q14 86247 := by
  unfold Certificate
  ext i j
  have tt : ∀ z : J × J,
    ((28:ℤ) • Q14 + C14 * diagonal s14 * Q14) z.1 z.2 =
      ((86247:ℤ) • C14) z.1 z.2 := by decide +kernel
  exact tt (i,j)

theorem reject14 (h : Model X f s14 C14) : False :=
  Shell.reject (D:=D14) h (by rfl) cert14 (by decide) (by decide +kernel) (by decide +kernel)

#print axioms reject14

def Q15 : Sq 6 :=
  !![2025,2835,2835,2205,2655,1395;
     2835,-1321,-14546,3087,3717,1953;
     2835,-14546,-1321,3087,3717,1953;
     2205,3087,3087,-2889,-15624,20034;
     2655,3717,3717,-15624,-1809,7119;
     1395,1953,1953,20034,7119,-4329]

def D15 : Sq 6 :=
  !![-464,-1230,0,-1980,-4424,0;
     0,9177,0,0,0,0;
     0,0,0,0,0,0;
     0,0,0,0,0,0;
     0,0,0,0,0,0;
     0,0,0,0,0,0]

theorem cert15 : Certificate s15 C15 Q15 119025 := by
  unfold Certificate
  ext i j
  have tt : ∀ z : J × J,
    ((28:ℤ) • Q15 + C15 * diagonal s15 * Q15) z.1 z.2 =
      ((119025:ℤ) • C15) z.1 z.2 := by decide +kernel
  exact tt (i,j)

theorem reject15 (h : Model X f s15 C15) : False :=
  Shell.reject (D:=D15) h (by rfl) cert15 (by decide) (by decide +kernel) (by decide +kernel)

#print axioms reject15

end Six29
