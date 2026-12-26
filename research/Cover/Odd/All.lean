import Cover.Gate
import Cover.Odd.Collection
import Cover.Odd.Modular

namespace Upper29.Cover.OddLift
set_option maxRecDepth 15000
set_option maxHeartbeats 20000000

def previous : List ℕ := [35, 48, 49, 54, 73, 78, 101, 175, 180, 201, 270, 289, 311, 333, 350, 391, 399, 431, 460, 486, 550, 559, 570, 587, 594, 614, 660, 673, 736, 811, 941, 955, 969, 989, 996, 1004, 1006, 1015, 1070, 1110, 1150, 1156, 1988, 1186, 1204, 1269, 1297, 1305, 1307, 1357, 1359, 1385, 1429, 1431, 1438, 1456, 1467, 1469, 1476, 1990, 1502, 1506, 1520, 1526, 1527, 1989, 1550, 1559, 1570, 1574, 1575, 1577, 1593, 1599, 1600, 1617, 1618, 1619, 1622, 1632, 1635, 1636, 1637, 1638, 1991, 1658, 1660, 1665, 1672, 1676, 1679, 1682, 1684, 1685, 1704, 1705, 1708, 1734, 1735, 1740, 1745, 1760, 1764, 1773, 1776, 1794, 1796, 1814, 1825, 1829, 1830, 1841, 1875, 1885, 1908, 1917, 1927, 1952, 1971, 1984]

noncomputable def labels : List Tag := list collection.rows modular previous

theorem modular_size : modular.length = 694 := by decide +kernel

theorem labels_length : labels.length = 22566 := by
  rw [labels,length,count,modular_size];rfl

theorem labels_rejected : Rejects labels := rejects_all collection.ok

end Upper29.Cover.OddLift
