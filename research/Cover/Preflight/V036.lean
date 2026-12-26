import Cover.Census
import Cover.Packets.J036
import Cover.Sheets.H1734
import Cover.Sheets.H1736
import Cover.Sheets.H1739
import Cover.Sheets.H1741
import Cover.Sheets.H1743
import Cover.Sheets.H1744
import Cover.Sheets.H1745
import Cover.Sheets.H1746
import Cover.Sheets.H1750
import Cover.Sheets.H1755
import Cover.Sheets.H1758
import Cover.Sheets.H1764
import Cover.Sheets.H1768
import Cover.Sheets.H1769
import Cover.Sheets.H1770
import Cover.Sheets.H1774

namespace Upper29.Cover.Ends.Fast
set_option maxHeartbeats 120000000
set_option maxRecDepth 22000

theorem ready1734 : p1734.census s1734 0 0 0 = true := by decide +kernel
theorem end1734 : p1734.tail s1734 = true := by decide +kernel
theorem ready1735 : p1735.census s1735 1 1 1 = true := by decide +kernel
theorem end1735 : p1735.tail s1735 = true := by decide +kernel
theorem ready1736 : p1736.census s1736 1 1 1 = true := by decide +kernel
theorem end1736 : p1736.tail s1736 = true := by decide +kernel
theorem ready1737 : p1737.census s1737 2 2 4 = true := by decide +kernel
theorem end1737 : p1737.tail s1737 = true := by decide +kernel
theorem ready1739 : p1739.census s1739 1 1 1 = true := by decide +kernel
theorem end1739 : p1739.tail s1739 = true := by decide +kernel
theorem ready1741 : p1741.census s1741 3 3 6 = true := by decide +kernel
theorem end1741 : p1741.tail s1741 = true := by decide +kernel
theorem ready1742 : p1742.census s1742 2 2 4 = true := by decide +kernel
theorem end1742 : p1742.tail s1742 = true := by decide +kernel
theorem ready1743 : p1743.census s1743 1 1 1 = true := by decide +kernel
theorem end1743 : p1743.tail s1743 = true := by decide +kernel
theorem ready1744 : p1744.census s1744 2 1 2 = true := by decide +kernel
theorem end1744 : p1744.tail s1744 = true := by decide +kernel
theorem ready1745 : p1745.census s1745 0 0 0 = true := by decide +kernel
theorem end1745 : p1745.tail s1745 = true := by decide +kernel
theorem ready1746 : p1746.census s1746 2 2 3 = true := by decide +kernel
theorem end1746 : p1746.tail s1746 = true := by decide +kernel
theorem ready1747 : p1747.census s1747 1 1 1 = true := by decide +kernel
theorem end1747 : p1747.tail s1747 = true := by decide +kernel
theorem ready1751 : p1751.census s1751 0 0 0 = true := by decide +kernel
theorem end1751 : p1751.tail s1751 = true := by decide +kernel
theorem ready1757 : p1757.census s1757 0 0 0 = true := by decide +kernel
theorem end1757 : p1757.tail s1757 = true := by decide +kernel
theorem ready1758 : p1758.census s1758 2 2 4 = true := by decide +kernel
theorem end1758 : p1758.tail s1758 = true := by decide +kernel
theorem ready1764 : p1764.census s1764 1 1 1 = true := by decide +kernel
theorem end1764 : p1764.tail s1764 = true := by decide +kernel
theorem ready1768 : p1768.census s1768 0 0 0 = true := by decide +kernel
theorem end1768 : p1768.tail s1768 = true := by decide +kernel
theorem ready1769 : p1769.census s1769 7 5 24 = true := by decide +kernel
theorem end1769 : p1769.tail s1769 = true := by decide +kernel
theorem ready1770 : p1770.census s1770 0 0 0 = true := by decide +kernel
theorem end1770 : p1770.tail s1770 = true := by decide +kernel
theorem ready1774 : p1774.census s1774 0 0 0 = true := by decide +kernel
theorem end1774 : p1774.tail s1774 = true := by decide +kernel
theorem ready1775 : p1775.census s1775 1 1 1 = true := by decide +kernel
theorem end1775 : p1775.tail s1775 = true := by decide +kernel

end Upper29.Cover.Ends.Fast
