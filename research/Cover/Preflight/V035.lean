import Cover.Census
import Cover.Packets.J035
import Cover.Sheets.H1680
import Cover.Sheets.H1683
import Cover.Sheets.H1686
import Cover.Sheets.H1689
import Cover.Sheets.H1692
import Cover.Sheets.H1695
import Cover.Sheets.H1698
import Cover.Sheets.H1701
import Cover.Sheets.H1705
import Cover.Sheets.H1709
import Cover.Sheets.H1713
import Cover.Sheets.H1714
import Cover.Sheets.H1715
import Cover.Sheets.H1716
import Cover.Sheets.H1720
import Cover.Sheets.H1722

namespace Upper29.Cover.Ends.Fast
set_option maxHeartbeats 120000000
set_option maxRecDepth 22000

theorem ready1680 : p1680.census s1680 1 1 1 = true := by decide +kernel
theorem end1680 : p1680.tail s1680 = true := by decide +kernel
theorem ready1681 : p1681.census s1681 3 3 6 = true := by decide +kernel
theorem end1681 : p1681.tail s1681 = true := by decide +kernel
theorem ready1682 : p1682.census s1682 3 3 6 = true := by decide +kernel
theorem end1682 : p1682.tail s1682 = true := by decide +kernel
theorem ready1683 : p1683.census s1683 3 3 6 = true := by decide +kernel
theorem end1683 : p1683.tail s1683 = true := by decide +kernel
theorem ready1685 : p1685.census s1685 2 1 2 = true := by decide +kernel
theorem end1685 : p1685.tail s1685 = true := by decide +kernel
theorem ready1687 : p1687.census s1687 0 0 0 = true := by decide +kernel
theorem end1687 : p1687.tail s1687 = true := by decide +kernel
theorem ready1688 : p1688.census s1688 1 1 1 = true := by decide +kernel
theorem end1688 : p1688.tail s1688 = true := by decide +kernel
theorem ready1689 : p1689.census s1689 0 0 0 = true := by decide +kernel
theorem end1689 : p1689.tail s1689 = true := by decide +kernel
theorem ready1690 : p1690.census s1690 3 3 6 = true := by decide +kernel
theorem end1690 : p1690.tail s1690 = true := by decide +kernel
theorem ready1691 : p1691.census s1691 3 3 6 = true := by decide +kernel
theorem end1691 : p1691.tail s1691 = true := by decide +kernel
theorem ready1692 : p1692.census s1692 2 1 2 = true := by decide +kernel
theorem end1692 : p1692.tail s1692 = true := by decide +kernel
theorem ready1693 : p1693.census s1693 3 2 5 = true := by decide +kernel
theorem end1693 : p1693.tail s1693 = true := by decide +kernel
theorem ready1694 : p1694.census s1694 2 2 3 = true := by decide +kernel
theorem end1694 : p1694.tail s1694 = true := by decide +kernel
theorem ready1695 : p1695.census s1695 3 2 4 = true := by decide +kernel
theorem end1695 : p1695.tail s1695 = true := by decide +kernel
theorem ready1696 : p1696.census s1696 2 1 2 = true := by decide +kernel
theorem end1696 : p1696.tail s1696 = true := by decide +kernel
theorem ready1697 : p1697.census s1697 4 3 7 = true := by decide +kernel
theorem end1697 : p1697.tail s1697 = true := by decide +kernel
theorem ready1700 : p1700.census s1700 0 0 0 = true := by decide +kernel
theorem end1700 : p1700.tail s1700 = true := by decide +kernel
theorem ready1701 : p1701.census s1701 0 0 0 = true := by decide +kernel
theorem end1701 : p1701.tail s1701 = true := by decide +kernel
theorem ready1702 : p1702.census s1702 2 2 4 = true := by decide +kernel
theorem end1702 : p1702.tail s1702 = true := by decide +kernel
theorem ready1706 : p1706.census s1706 0 0 0 = true := by decide +kernel
theorem end1706 : p1706.tail s1706 = true := by decide +kernel
theorem ready1710 : p1710.census s1710 1 1 1 = true := by decide +kernel
theorem end1710 : p1710.tail s1710 = true := by decide +kernel
theorem ready1713 : p1713.census s1713 4 4 12 = true := by decide +kernel
theorem end1713 : p1713.tail s1713 = true := by decide +kernel
theorem ready1714 : p1714.census s1714 0 0 0 = true := by decide +kernel
theorem end1714 : p1714.tail s1714 = true := by decide +kernel
theorem ready1715 : p1715.census s1715 0 0 0 = true := by decide +kernel
theorem end1715 : p1715.tail s1715 = true := by decide +kernel
theorem ready1716 : p1716.census s1716 1 1 1 = true := by decide +kernel
theorem end1716 : p1716.tail s1716 = true := by decide +kernel
theorem ready1720 : p1720.census s1720 0 0 0 = true := by decide +kernel
theorem end1720 : p1720.tail s1720 = true := by decide +kernel
theorem ready1722 : p1722.census s1722 0 0 0 = true := by decide +kernel
theorem end1722 : p1722.tail s1722 = true := by decide +kernel
theorem ready1723 : p1723.census s1723 1 1 1 = true := by decide +kernel
theorem end1723 : p1723.tail s1723 = true := by decide +kernel

end Upper29.Cover.Ends.Fast
