import Six29.Scan.B00
import Six29.Scan.B01
import Six29.Scan.B02
import Six29.Scan.B03
import Six29.Scan.B04
import Six29.Scan.B05
import Six29.Scan.B06
import Six29.Scan.B07
import Six29.Scan.B08
import Six29.Scan.B09
import Six29.Scan.B10
import Six29.Scan.B11
import Six29.Scan.B12
import Six29.Scan.B13
import Six29.Scan.B14
import Six29.Scan.B15
import Six29.Scan.B16
import Six29.Scan.B17
import Six29.Scan.B18
import Six29.Scan.B19
import Six29.Scan.B20
import Six29.Scan.B21
import Six29.Scan.B22
import Six29.Scan.B23
import Six29.Scan.B24
import Six29.Scan.B25
import Six29.Scan.B26
import Six29.Scan.B27
import Six29.Scan.B28
import Six29.Scan.B29
import Six29.Scan.B30
import Six29.Scan.B31
import Six29.Scan.B32
import Six29.Scan.B33
import Six29.Scan.B34
import Six29.Scan.B35
import Six29.Scan.B36
import Six29.Scan.B37
import Six29.Scan.B38
import Six29.Scan.B39
import Six29.Scan.B40
import Six29.Scan.B41
import Six29.Scan.B42
import Six29.Scan.B43
import Six29.Scan.B44
import Six29.Scan.B45
import Six29.Scan.B46
import Six29.Scan.B47
import Six29.Scan.B48
import Six29.Scan.B49

namespace Six29.Scalar
set_option maxRecDepth 32000
set_option maxHeartbeats 30000000
theorem tested : shapes.all level1 = true := by
  have e : shapes = page00 ++
      page01 ++
      page02 ++
      page03 ++
      page04 ++
      page05 ++
      page06 ++
      page07 ++
      page08 ++
      page09 ++
      page10 ++
      page11 ++
      page12 ++
      page13 ++
      page14 ++
      page15 ++
      page16 ++
      page17 ++
      page18 ++
      page19 ++
      page20 ++
      page21 ++
      page22 ++
      page23 ++
      page24 ++
      page25 ++
      page26 ++
      page27 ++
      page28 ++
      page29 ++
      page30 ++
      page31 ++
      page32 ++
      page33 ++
      page34 ++
      page35 ++
      page36 ++
      page37 ++
      page38 ++
      page39 ++
      page40 ++
      page41 ++
      page42 ++
      page43 ++
      page44 ++
      page45 ++
      page46 ++
      page47 ++
      page48 ++
      page49 := by decide +kernel
  rw [e]
  simp only [List.all_append, test00,
    test01,
    test02,
    test03,
    test04,
    test05,
    test06,
    test07,
    test08,
    test09,
    test10,
    test11,
    test12,
    test13,
    test14,
    test15,
    test16,
    test17,
    test18,
    test19,
    test20,
    test21,
    test22,
    test23,
    test24,
    test25,
    test26,
    test27,
    test28,
    test29,
    test30,
    test31,
    test32,
    test33,
    test34,
    test35,
    test36,
    test37,
    test38,
    test39,
    test40,
    test41,
    test42,
    test43,
    test44,
    test45,
    test46,
    test47,
    test48,
    test49, Bool.and_self]

end Six29.Scalar
