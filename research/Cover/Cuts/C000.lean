import Cover.Filters.Q0000
import Cover.Filters.Q0001
import Cover.Filters.Q0002
import Cover.Filters.Q0003
import Cover.Filters.Q0004
import Cover.Filters.Q0005
import Cover.Filters.Q0006
import Cover.Filters.Q0007
import Cover.Filters.Q0008
import Cover.Filters.Q0009
import Cover.Filters.Q0010
import Cover.Filters.Q0011
import Cover.Filters.Q0012
import Cover.Filters.Q0013
import Cover.Filters.Q0014
import Cover.Filters.Q0015
import Cover.Filter

namespace Upper29.Cover.Filter
open Global29
set_option maxHeartbeats 6000000
set_option maxRecDepth 20000

theorem part0000 : Retain bank27 fit27 27 0 128 := (Retain.merge (Retain.merge (rank_slice pass0) (rank_slice pass32)) (Retain.merge (rank_slice pass64) (rank_slice pass96)))
theorem part0001 : Retain bank27 fit27 27 128 128 := (Retain.merge (Retain.merge (rank_slice pass128) (rank_slice pass160)) (Retain.merge (rank_slice pass192) (rank_slice pass224)))
theorem part0002 : Retain bank27 fit27 27 256 128 := (Retain.merge (Retain.merge (rank_slice pass256) (rank_slice pass288)) (Retain.merge (rank_slice pass320) (rank_slice pass352)))
theorem part0003 : Retain bank27 fit27 27 384 128 := (Retain.merge (Retain.merge (rank_slice pass384) (rank_slice pass416)) (Retain.merge (rank_slice pass448) (rank_slice pass480)))
theorem part0004 : Retain bank27 fit27 27 512 128 := (Retain.merge (Retain.merge (rank_slice pass512) (rank_slice pass544)) (Retain.merge (rank_slice pass576) (rank_slice pass608)))
theorem part0005 : Retain bank27 fit27 27 640 128 := (Retain.merge (Retain.merge (rank_slice pass640) (rank_slice pass672)) (Retain.merge (rank_slice pass704) (rank_slice pass736)))
theorem part0006 : Retain bank27 fit27 27 768 128 := (Retain.merge (Retain.merge (rank_slice pass768) (rank_slice pass800)) (Retain.merge (rank_slice pass832) (rank_slice pass864)))
theorem part0007 : Retain bank27 fit27 27 896 128 := (Retain.merge (Retain.merge (rank_slice pass896) (rank_slice pass928)) (Retain.merge (rank_slice pass960) (rank_slice pass992)))
theorem part0008 : Retain bank27 fit27 27 1024 128 := (Retain.merge (Retain.merge (rank_slice pass1024) (rank_slice pass1056)) (Retain.merge (rank_slice pass1088) (rank_slice pass1120)))
theorem part0009 : Retain bank27 fit27 27 1152 128 := (Retain.merge (Retain.merge (rank_slice pass1152) (rank_slice pass1184)) (Retain.merge (rank_slice pass1216) (rank_slice pass1248)))
theorem part0010 : Retain bank27 fit27 27 1280 128 := (Retain.merge (Retain.merge (rank_slice pass1280) (rank_slice pass1312)) (Retain.merge (rank_slice pass1344) (rank_slice pass1376)))
theorem part0011 : Retain bank27 fit27 27 1408 128 := (Retain.merge (Retain.merge (rank_slice pass1408) (rank_slice pass1440)) (Retain.merge (rank_slice pass1472) (rank_slice pass1504)))
theorem part0012 : Retain bank27 fit27 27 1536 128 := (Retain.merge (Retain.merge (rank_slice pass1536) (rank_slice pass1568)) (Retain.merge (rank_slice pass1600) (rank_slice pass1632)))
theorem part0013 : Retain bank27 fit27 27 1664 128 := (Retain.merge (Retain.merge (rank_slice pass1664) (rank_slice pass1696)) (Retain.merge (rank_slice pass1728) (rank_slice pass1760)))
theorem part0014 : Retain bank27 fit27 27 1792 128 := (Retain.merge (Retain.merge (rank_slice pass1792) (rank_slice pass1824)) (Retain.merge (rank_slice pass1856) (rank_slice pass1888)))
theorem part0015 : Retain bank27 fit27 27 1920 128 := (Retain.merge (Retain.merge (rank_slice pass1920) (rank_slice pass1952)) (Retain.merge (rank_slice pass1984) (rank_slice pass2016)))

theorem group000 : Retain bank27 fit27 27 0 2048 :=
  (Retain.merge (Retain.merge (Retain.merge (Retain.merge part0000 part0001) (Retain.merge part0002 part0003)) (Retain.merge (Retain.merge part0004 part0005) (Retain.merge part0006 part0007))) (Retain.merge (Retain.merge (Retain.merge part0008 part0009) (Retain.merge part0010 part0011)) (Retain.merge (Retain.merge part0012 part0013) (Retain.merge part0014 part0015))))

end Upper29.Cover.Filter
