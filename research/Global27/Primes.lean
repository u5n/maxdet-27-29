import Global27.Two
import Global27.Odd

/-! # Fifteen concrete local checks

The odd characters are specified by bit vectors. Their multiplication
and additive-inverse tables are independently checked in the kernel.
-/
namespace Global27
set_option maxHeartbeats 50000000

def residue3 : Residue :=
  ⟨3,true,fun n => Nat.testBit 4 n,by decide,by decide +kernel⟩

def residue5 : Residue :=
  ⟨5,false,fun n => Nat.testBit 12 n,by decide,by decide +kernel⟩

def residue7 : Residue :=
  ⟨7,true,fun n => Nat.testBit 104 n,by decide,by decide +kernel⟩

def residue11 : Residue :=
  ⟨11,true,fun n => Nat.testBit 1476 n,by decide,by decide +kernel⟩

def residue13 : Residue :=
  ⟨13,false,fun n => Nat.testBit 2532 n,by decide,by decide +kernel⟩

def residue17 : Residue :=
  ⟨17,false,fun n => Nat.testBit 23784 n,by decide,by decide +kernel⟩

def residue19 : Residue :=
  ⟨19,true,fun n => Nat.testBit 324876 n,by decide,by decide +kernel⟩

def residue23 : Residue :=
  ⟨23,true,fun n => Nat.testBit 8047776 n,by decide,by decide +kernel⟩

def residue29 : Residue :=
  ⟨29,false,fun n => Nat.testBit 204397836 n,by decide,by decide +kernel⟩

def residue31 : Residue :=
  ⟨31,true,fun n => Nat.testBit 1843574856 n,by decide,by decide +kernel⟩

def residue37 : Residue :=
  ⟨37,false,fun n => Nat.testBit 41370444132 n,by decide,by decide +kernel⟩

def residue41 : Residue :=
  ⟨41,false,fun n => Nat.testBit 328519579848 n,by decide,by decide +kernel⟩

def residue43 : Residue :=
  ⟨43,true,fun n => Nat.testBit 5117392458156 n,by decide,by decide +kernel⟩

def residue47 : Residue :=
  ⟨47,true,fun n => Nat.testBit 136111353015328 n,by decide,by decide +kernel⟩

def primes : List Witt := [Two.test,
  residue3.test,residue5.test,residue7.test,residue11.test,
  residue13.test,residue17.test,residue19.test,residue23.test,
  residue29.test,residue31.test,residue37.test,residue41.test,
  residue43.test,residue47.test]

end Global27
