import Index
import Routing
namespace Walk49.Data
open Fast C49aSunflower.CoreMasks
set_option maxHeartbeats 190000000
set_option maxRecDepth 40000

private theorem same0 : ∀ a, unpack rows 0 a = book 0 a := by decide +kernel
private theorem same1 : ∀ a, unpack rows 1 a = book 1 a := by decide +kernel
private theorem same2 : ∀ a, unpack rows 2 a = book 2 a := by decide +kernel
private theorem same3 : ∀ a, unpack rows 3 a = book 3 a := by decide +kernel
private theorem same4 : ∀ a, unpack rows 4 a = book 4 a := by decide +kernel
private theorem same5 : ∀ a, unpack rows 5 a = book 5 a := by decide +kernel
private theorem same6 : ∀ a, unpack rows 6 a = book 6 a := by decide +kernel
private theorem same7 : ∀ a, unpack rows 7 a = book 7 a := by decide +kernel
private theorem same8 : ∀ a, unpack rows 8 a = book 8 a := by decide +kernel
private theorem same9 : ∀ a, unpack rows 9 a = book 9 a := by decide +kernel
private theorem same10 : ∀ a, unpack rows 10 a = book 10 a := by decide +kernel
private theorem same11 : ∀ a, unpack rows 11 a = book 11 a := by decide +kernel
private theorem same12 : ∀ a, unpack rows 12 a = book 12 a := by decide +kernel
private theorem same13 : ∀ a, unpack rows 13 a = book 13 a := by decide +kernel
private theorem same14 : ∀ a, unpack rows 14 a = book 14 a := by decide +kernel
private theorem same15 : ∀ a, unpack rows 15 a = book 15 a := by decide +kernel
private theorem same16 : ∀ a, unpack rows 16 a = book 16 a := by decide +kernel
private theorem same17 : ∀ a, unpack rows 17 a = book 17 a := by decide +kernel
private theorem same18 : ∀ a, unpack rows 18 a = book 18 a := by decide +kernel
private theorem same19 : ∀ a, unpack rows 19 a = book 19 a := by decide +kernel
private theorem same20 : ∀ a, unpack rows 20 a = book 20 a := by decide +kernel
private theorem same21 : ∀ a, unpack rows 21 a = book 21 a := by decide +kernel
private theorem same22 : ∀ a, unpack rows 22 a = book 22 a := by decide +kernel
private theorem same23 : ∀ a, unpack rows 23 a = book 23 a := by decide +kernel
private theorem same24 : ∀ a, unpack rows 24 a = book 24 a := by decide +kernel
private theorem same25 : ∀ a, unpack rows 25 a = book 25 a := by decide +kernel
theorem sameBook : ∀ i a, unpack rows i a = book i a := by
  intro i
  fin_cases i
  · exact same0
  · exact same1
  · exact same2
  · exact same3
  · exact same4
  · exact same5
  · exact same6
  · exact same7
  · exact same8
  · exact same9
  · exact same10
  · exact same11
  · exact same12
  · exact same13
  · exact same14
  · exact same15
  · exact same16
  · exact same17
  · exact same18
  · exact same19
  · exact same20
  · exact same21
  · exact same22
  · exact same23
  · exact same24
  · exact same25
end Walk49.Data
