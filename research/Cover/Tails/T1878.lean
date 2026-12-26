import Cover.CruiseCorrect
import Cover.Packets.J039

namespace Upper29.Cover.Ends.Fast
set_option maxHeartbeats 160000000
set_option maxRecDepth 24000

def core1878 : Raw := ⟨[[],[],[],[],[],[],[],[],[],[],[],[(26, -1)],[(26, -1)],[(26, -1)],[(20, -1)],[(20, -1)],[(21, -1)],[(21, -1)],[(25, -1)],[(25, -1)],[(14, -1),(15, -1)],[(16, -1),(17, -1)],[(23, -1)],[(22, -1),(24, -1)],[(23, -1),(25, -1)],[(18, -1),(19, -1),(24, -1)],[(11, -1),(12, -1),(13, -1)]]⟩
def vol1878 : Nat := 0x5c1b0d758ab5b4a08c280000000000000
def omit1878 : Nat := 0x0
def hints1878 : List Hint := []

theorem good1878 : p1878.checkHints (sample core1878 vol1878) omit1878 hints1878 = true := by decide +kernel

theorem pass1878 : p1878.ticks (sample core1878 vol1878) omit1878 = true := by apply Cruise.checkedWhole; decide +kernel

def core1882 : Raw := ⟨[[],[],[],[],[],[],[],[],[],[],[],[],[(18, -1)],[(18, -1)],[(22, -1)],[(22, -1)],[(26, -1)],[(26, -1)],[(12, -1),(13, -1)],[(20, -1)],[(19, -1),(21, -1)],[(20, -1),(22, -1)],[(14, -1),(15, -1),(21, -1)],[(24, -1)],[(23, -1),(25, -1)],[(24, -1),(26, -1)],[(16, -1),(17, -1),(25, -1)]]⟩
def vol1882 : Nat := 0x5c31cbba86e5519299e30000000000000
def omit1882 : Nat := 0x0
def hints1882 : List Hint := []

theorem good1882 : p1882.checkHints (sample core1882 vol1882) omit1882 hints1882 = true := by decide +kernel

theorem pass1882 : p1882.ticks (sample core1882 vol1882) omit1882 = true := by apply Cruise.checkedWhole; decide +kernel

def core1885 : Raw := ⟨[[],[],[],[],[],[],[],[],[],[],[],[],[(18, -1)],[(18, -1)],[(19, -1)],[(19, -1)],[(25, -1)],[(25, -1)],[(12, -1),(13, -1)],[(14, -1),(15, -1)],[(22, -1)],[(26, -1)],[(20, -1),(23, -1)],[(22, -1),(26, -1)],[(25, -1),(26, -1)],[(16, -1),(17, -1),(24, -1)],[(21, -1),(23, -1),(24, -1)]]⟩
def vol1885 : Nat := 0x5c36dbbe603b6bb322d30000000000000
def omit1885 : Nat := 0x0
def hints1885 : List Hint := []

theorem good1885 : p1885.checkHints (sample core1885 vol1885) omit1885 hints1885 = true := by decide +kernel

theorem pass1885 : p1885.ticks (sample core1885 vol1885) omit1885 = true := by apply Cruise.checkedWhole; decide +kernel

def core1891 : Raw := ⟨[[],[],[],[],[],[],[],[],[],[],[],[],[(20, -1)],[(20, -1)],[(21, -1)],[(21, -1)],[(26, -1)],[(26, -1)],[(25, -1)],[(25, -1)],[(12, -1),(13, -1)],[(14, -1),(15, -1)],[(23, -1),(24, -1)],[(22, -1),(26, -1)],[(22, -1),(25, -1)],[(18, -1),(19, -1),(24, -1)],[(16, -1),(17, -1),(23, -1)]]⟩
def vol1891 : Nat := 0x5c329e2b3d7110471dc40000000000000
def omit1891 : Nat := 0x0
def hints1891 : List Hint := []

theorem good1891 : p1891.checkHints (sample core1891 vol1891) omit1891 hints1891 = true := by decide +kernel

theorem pass1891 : p1891.ticks (sample core1891 vol1891) omit1891 = true := by apply Cruise.checkedWhole; decide +kernel

def core1896 : Raw := ⟨[[],[],[],[],[],[],[],[],[],[],[],[],[],[],[(22, -1)],[(22, -1)],[(23, -1)],[(23, -1)],[(20, -1),(21, -1)],[(20, -1),(21, -1)],[(18, -1),(19, -1),(26, -1)],[(18, -1),(19, -1),(26, -1)],[(14, -1),(15, -1)],[(16, -1),(17, -1)],[(25, -1)],[(24, -1),(26, -1)],[(20, -1),(21, -1),(25, -1)]]⟩
def vol1896 : Nat := 0x5c48fe21651737ccf6bb0000000000000
def omit1896 : Nat := 0xf3
def hints1896 : List Hint := [0x80004200093d6dc58579818181797981818d757d7d79797d7d7d7d7d7d7d7d7d7d7d7d800d77e0667feeb88c7d8004d1f67d8009f7684d8005b8c1887feeb3e6967feeb3e696800258b696800258b6968032cd8b5f7fdff11dce7ffa840ce57ffa840ce57fed6da20b7fed6da20b7ff9b2ccad7ff9b2ccad7ff9b2ccad7ff9b2ccad7ff9b2ccad7ff9b2ccad7ff9b2ccad7ff9b2ccad7ff9b2ccad7ff9b2ccad7ff9b2ccad7ff9b2ccad000000000000000100000000000000011f85b7a85f2198330000,0x80004200093d6dc58579818181797981817d7d8d7579797d7d7d7d7d7d7d7d7d7d7d7d800d77e0667feeb88c7d8004d1f67d8005b8c1888009f7684d7feeb3e6967feeb3e696800258b696800258b6967ffa840ce57ffa840ce58032cd8b5f7fdff11dce7fed6da20b7fed6da20b7ff9b2ccad7ff9b2ccad7ff9b2ccad7ff9b2ccad7ff9b2ccad7ff9b2ccad7ff9b2ccad7ff9b2ccad7ff9b2ccad7ff9b2ccad7ff9b2ccad7ff9b2ccad000000000000000100000000000000011f85b7a85f2198330001,0x80000e000136c5e17f83877777837f7b7b8787878787878383838383838383838383837fff5bcaf28000e298e68001d0f2e07ffd7c8caa7ffd7c8caa80001433107ffec276b47ffe1615037ffe161503800154a7fc800154a7fc800154a7fc800154a7fc8001dcf94d8001dcf94d80008b3cf180008b3cf180008b3cf180008b3cf180008b3cf180008b3cf180008b3cf180008b3cf180008b3cf180008b3cf180008b3cf180008b3cf17ffeae00035d325081817d7d7d797985858989898981818181818181818181818181817fff799aed80003f1b807ffee395c47fff7ccfd27fff7ccfd27ffe47e5567ffdccde26800095edf2800095edf2800237d8f1800237d8f1800237d8f1800237d8f180007aeff980007aeff97fffffe8c97fffffe8c97fffffe8c97fffffe8c97fffffe8c97fffffe8c97fffffe8c97fffffe8c97fffffe8c97fffffe8c97fffffe8c97fffffe8c97fff8e00004af7648189757d7d817989897d7d7d7d85857d7d7d7d7d7d7d7d7d7d7d7d8000d785fd80027f9c367ffd57f0247fff0859547fff0859548001612d467fff0bc9c08002c6d46d8002c6d46d7fff23dda07fff23dda07fff23dda07fff23dda080019ca21a80019ca21a7fff473e947fff473e947fff473e947fff473e947fff473e947fff473e947fff473e947fff473e947fff473e947fff473e947fff473e947fff473e947fffc600014c2d0679817d7d7d89917d7d7d7d7d7d79798181818181818181818181817fff111817800032da687fff2685b07ffed2bfd87ffed2bfd88002aa13da8004c54d9a80002f2b4480002f2b447ffef438c07ffef438c07ffef438c07ffef438c07ffe295f1d7ffe295f1d80004498dd80004498dd80004498dd80004498dd80004498dd80004498dd80004498dd80004498dd80004498dd80004498dd80004498dd80004498dd00000007000000110000000c0000002500030dea000343b70004,0x80009000152dfd418377836f7b77777f7f83837f7f83837f7f7f7f7f7f7f7f7f7f7f7f8001bbe2447fe9a6ad98800a1767d67fceda3d7c7ff1c1c2be7fe2bfac817fe2bfac817ff77a2ebb7ff77a2ebb80064357d280064357d27ffdccd01f7ffdccd01f80104f4ea580104f4ea57fffd5b44d7fffd5b44d7fffd5b44d7fffd5b44d7fffd5b44d7fffd5b44d7fffd5b44d7fffd5b44d7fffd5b44d7fffd5b44d7fffd5b44d7fffd5b44d00000000000000010000000000000001097b30c75e253b270005,0x80009000152dfd418377837b6f77777f7f7f7f838383837f7f7f7f7f7f7f7f7f7f7f7f8001bbe2447fe9a6ad98800a1767d67ff1c1c2be7fceda3d7c7fe2bfac817fe2bfac817ff77a2ebb7ff77a2ebb7ffdccd01f7ffdccd01f80064357d280064357d280104f4ea580104f4ea57fffd5b44d7fffd5b44d7fffd5b44d7fffd5b44d7fffd5b44d7fffd5b44d7fffd5b44d7fffd5b44d7fffd5b44d7fffd5b44d7fffd5b44d7fffd5b44d00000000000000010000000000000001097b30c75e253b270006,0x7fff960003ad1f1c877f7f8383838383837f7f7f7f7f7f7b7b7b7b7b7b7b7b7b7b7b7b80028856e88000166e577fffc5637a80016aa0fa80016aa0fa8001a850448001a85044800160469c800160469c7ffff5fcff7ffff5fcff7ffff5fcff7ffff5fcff800048a14d800048a14d7ffe9d532e7ffe9d532e7ffe9d532e7ffe9d532e7ffe9d532e7ffe9d532e7ffe9d532e7ffe9d532e7ffe9d532e7ffe9d532e7ffe9d532e7ffe9d532e00000000000000010000000000000001060e0a3a080203bd0007]

theorem good1896 : p1896.checkHints (sample core1896 vol1896) omit1896 hints1896 = true := by decide +kernel

theorem pass1896 : p1896.ticks (sample core1896 vol1896) omit1896 = true := by apply Cruise.checkedWhole; decide +kernel

def core1901 : Raw := ⟨[[],[],[],[],[],[],[],[],[],[],[],[(24, -1)],[(24, -1)],[(24, -1)],[(22, -1)],[(22, -1)],[(23, -1)],[(23, -1)],[(26, -1)],[(26, -1)],[(25, -1)],[(25, -1)],[(14, -1),(15, -1)],[(16, -1),(17, -1)],[(11, -1),(12, -1),(13, -1)],[(20, -1),(21, -1),(26, -1)],[(18, -1),(19, -1),(25, -1)]]⟩
def vol1901 : Nat := 0x5c2add90facd86123aa80000000000000
def omit1901 : Nat := 0x0
def hints1901 : List Hint := []

theorem good1901 : p1901.checkHints (sample core1901 vol1901) omit1901 hints1901 = true := by decide +kernel

theorem pass1901 : p1901.ticks (sample core1901 vol1901) omit1901 = true := by apply Cruise.checkedWhole; decide +kernel

def core1904 : Raw := ⟨[[],[],[],[],[],[],[],[],[],[],[],[],[(20, -1)],[(20, -1)],[(24, -1)],[(24, -1)],[(26, -1)],[(26, -1)],[(25, -1)],[(25, -1)],[(12, -1),(13, -1)],[(22, -1)],[(21, -1),(23, -1)],[(22, -1),(24, -1)],[(14, -1),(15, -1),(23, -1)],[(18, -1),(19, -1),(26, -1)],[(16, -1),(17, -1),(25, -1)]]⟩
def vol1904 : Nat := 0x5c4195fa28999795a4440000000000000
def omit1904 : Nat := 0x0
def hints1904 : List Hint := []

theorem good1904 : p1904.checkHints (sample core1904 vol1904) omit1904 hints1904 = true := by decide +kernel

theorem pass1904 : p1904.ticks (sample core1904 vol1904) omit1904 = true := by apply Cruise.checkedWhole; decide +kernel

def core1907 : Raw := ⟨[[],[],[],[],[],[],[],[],[],[],[],[],[(20, -1)],[(20, -1)],[(21, -1)],[(21, -1)],[(24, -1)],[(24, -1)],[(25, -1)],[(25, -1)],[(12, -1),(13, -1)],[(14, -1),(15, -1)],[(26, -1)],[(24, -1),(26, -1)],[(16, -1),(17, -1),(23, -1)],[(18, -1),(19, -1),(26, -1)],[(22, -1),(23, -1),(25, -1)]]⟩
def vol1907 : Nat := 0x5c473a7b3db8e19f6b5f0000000000000
def omit1907 : Nat := 0x0
def hints1907 : List Hint := []

theorem good1907 : p1907.checkHints (sample core1907 vol1907) omit1907 hints1907 = true := by decide +kernel

theorem pass1907 : p1907.ticks (sample core1907 vol1907) omit1907 = true := by apply Cruise.checkedWhole; decide +kernel

def core1910 : Raw := ⟨[[],[],[],[],[],[],[],[],[],[],[],[],[(22, -1)],[(22, -1)],[(24, -1)],[(24, -1)],[(23, -1)],[(23, -1)],[(26, -1)],[(26, -1)],[(25, -1)],[(25, -1)],[(12, -1),(13, -1)],[(16, -1),(17, -1),(24, -1)],[(14, -1),(15, -1),(23, -1)],[(20, -1),(21, -1),(26, -1)],[(18, -1),(19, -1),(25, -1)]]⟩
def vol1910 : Nat := 0x5c515b30da139a77a0800000000000000
def omit1910 : Nat := 0x0
def hints1910 : List Hint := []

theorem good1910 : p1910.checkHints (sample core1910 vol1910) omit1910 hints1910 = true := by decide +kernel

theorem pass1910 : p1910.ticks (sample core1910 vol1910) omit1910 = true := by apply Cruise.checkedWhole; decide +kernel

end Upper29.Cover.Ends.Fast
