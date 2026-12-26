import Types29.Scan.B00
import Types29.Scan.B01
import Types29.Scan.B02
import Types29.Scan.B03
import Types29.Scan.B04
import Types29.Scan.B05
import Types29.Scan.B06
import Types29.Scan.B07
import Types29.Scan.B08
import Types29.Scan.B09
import Types29.Scan.B10
import Types29.Scan.B11
import Types29.Scan.B12
import Types29.Scan.B13
import Types29.Scan.B14
import Types29.Scan.B15
import Types29.Scan.B16
import Types29.Scan.B17
import Types29.Scan.B18
import Types29.Scan.B19
import Types29.Scan.B20
import Types29.Scan.B21
import Types29.Scan.B22
import Types29.Scan.B23
import Types29.Scan.B24

namespace Types29.Scalar
set_option maxRecDepth 16000
set_option maxHeartbeats 5000000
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
      page24 := by decide +kernel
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
    test24, Bool.and_self]

end Types29.Scalar
