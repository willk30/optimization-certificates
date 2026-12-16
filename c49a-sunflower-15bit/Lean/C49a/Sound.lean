module
public import C49a.Trie

/-!
A fork prepends one low bit. If three encoded sets have equal intersections, the
low bits agree or exactly one is high. In the second case the three suffixes
would witness a failure of `avoid`. In the first case recurse down one child.
-/

@[expose] public section
namespace C49aSunflower.Trie
open C49aSunflower.Gluing

def push (b : Bool) (x : ℕ) := 2*x + b.toNat

theorem low (b : Bool) (x : ℕ) : (push b x).testBit 0 = b := by
  rw [Nat.testBit_zero]
  cases b <;> simp [push, Nat.add_mod]

theorem high (b : Bool) (x k : ℕ) : (push b x).testBit (k+1) = x.testBit k := by
  rw [Nat.testBit_succ, show push b x / 2 = x from by cases b <;> simp [push]; omega]

def words : T → Finset ℕ
  | .nil => ∅
  | .tip => {0}
  | .fork l r => (words l).image (push false) ∪ (words r).image (push true)

theorem mem_fork {x : ℕ} {l r : T} (h : x ∈ words (.fork l r)) :
    (∃ a ∈ words l, push false a = x) ∨ (∃ b ∈ words r, push true b = x) := by
  simpa only [words, Finset.mem_union, Finset.mem_image] using h

theorem card_words (t : T) : (words t).card = size t := by
  induction t with
  | nil | tip => simp [words, size]
  | fork l r hl hr =>
    have inj (b : Bool) : Function.Injective (push b) := by
      unfold Function.Injective push
      intros
      omega
    have hd : Disjoint ((words l).image (push false)) ((words r).image (push true)) := by
      rw [Finset.disjoint_left]
      intro x hx hy
      obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨b, _, h⟩ := Finset.mem_image.mp hy
      simp [push] at h
      omega
    rw [words, Finset.card_union_of_disjoint hd, Finset.card_image_of_injective _ (inj _),
        Finset.card_image_of_injective _ (inj _), size, hl, hr]

def Compat (x y z : ℕ) : Prop :=
  ∀ k, (x.testBit k && y.testBit k) = (x.testBit k && z.testBit k) ∧
       (x.testBit k && y.testBit k) = (y.testBit k && z.testBit k)

theorem Compat.tail {a b c : Bool} {x y z : ℕ}
    (h : Compat (push a x) (push b y) (push c z)) : Compat x y z := by
  intro k
  simpa only [high] using h (k+1)

theorem Compat.head {a b c : Bool} {x y z : ℕ}
    (h : Compat (push a x) (push b y) (push c z)) :
    (a && b) = (a && c) ∧ (a && b) = (b && c) := by
  simpa only [low] using h 0

theorem Compat.rot {x y z : ℕ} (h : Compat x y z) : Compat y z x := by
  intro k
  obtain ⟨p,q⟩ := h k
  rw [Bool.and_comm _ (x.testBit k), Bool.and_comm (z.testBit k) _, ← q, ← p]
  exact ⟨rfl, rfl⟩

theorem avoid_sound (n : ℕ) (l m r : T) (h : avoid n l m r = true)
    {x y z : ℕ} (hx : x ∈ words l) (hy : y ∈ words m) (hz : z ∈ words r)
    (hc : Compat x y z) : False := by
  induction n generalizing l m r x y z with
  | zero =>
    change (empty l || empty m || empty r) = true at h
    have aux {a : ℕ} {t : T} (h : a ∈ words t) : empty t = false := by
      cases t <;> simp_all [words, empty]
    simp [aux hx, aux hy, aux hz] at h
  | succ n ih =>
    cases l with
    | nil => simp [words] at hx
    | tip => exact Bool.noConfusion (show false = true from h)
    | fork a b =>
    cases m with
    | nil => simp [words] at hy
    | tip => exact Bool.noConfusion (show false = true from h)
    | fork c d =>
    cases r with
    | nil => simp [words] at hz
    | tip => exact Bool.noConfusion (show false = true from h)
    | fork e f =>
    change (avoid n a c e && avoid n b c e && avoid n a d e &&
      avoid n a c f && avoid n b d f) = true at h
    simp only [Bool.and_eq_true] at h
    obtain ⟨⟨⟨⟨h0,h1⟩,h2⟩,h3⟩,h4⟩ := h
    rcases mem_fork hx with ⟨i,hi,rfl⟩ | ⟨i,hi,rfl⟩ <;>
      rcases mem_fork hy with ⟨j,hj,rfl⟩ | ⟨j,hj,rfl⟩ <;>
      rcases mem_fork hz with ⟨k,hk,rfl⟩ | ⟨k,hk,rfl⟩
    · exact ih a c e h0 hi hj hk hc.tail
    · exact ih a c f h3 hi hj hk hc.tail
    · exact ih a d e h2 hi hj hk hc.tail
    · have := hc.head; contradiction
    · exact ih b c e h1 hi hj hk hc.tail
    · have := hc.head; contradiction
    · have := hc.head; contradiction
    · exact ih b d f h4 hi hj hk hc.tail

theorem safe_sound (n : ℕ) (t : T) (h : safe n t = true)
    {x y z : ℕ} (hx : x ∈ words t) (hy : y ∈ words t) (hz : z ∈ words t)
    (hc : Compat x y z) : x = y ∧ y = z := by
  induction n generalizing t x y z with
  | zero =>
    cases t with
    | nil => simp [words] at hx
    | tip => simp [words] at hx hy hz; simp [hx,hy,hz]
    | fork => exact Bool.noConfusion (show false = true from h)
  | succ n ih =>
    cases t with
    | nil => simp [words] at hx
    | tip => exact Bool.noConfusion (show false = true from h)
    | fork a b =>
    change (safe n a && safe n b && avoid n a a b) = true at h
    simp only [Bool.and_eq_true] at h
    obtain ⟨⟨ha,hb⟩,hab⟩ := h
    rcases mem_fork hx with ⟨i,hi,rfl⟩ | ⟨i,hi,rfl⟩ <;>
      rcases mem_fork hy with ⟨j,hj,rfl⟩ | ⟨j,hj,rfl⟩ <;>
      rcases mem_fork hz with ⟨k,hk,rfl⟩ | ⟨k,hk,rfl⟩
    · obtain ⟨rfl,rfl⟩ := ih a ha hi hj hk hc.tail
      exact ⟨rfl,rfl⟩
    · exact (avoid_sound n a a b hab hi hj hk hc.tail).elim
    · exact (avoid_sound n a a b hab hk hi hj hc.tail.rot.rot).elim
    · have := hc.head; contradiction
    · exact (avoid_sound n a a b hab hj hk hi hc.tail.rot).elim
    · have := hc.head; contradiction
    · have := hc.head; contradiction
    · obtain ⟨rfl,rfl⟩ := ih b hb hi hj hk hc.tail
      exact ⟨rfl,rfl⟩

theorem safe_lt (n : ℕ) (t : T) (h : safe n t = true)
    {x : ℕ} (hx : x ∈ words t) : x < 2^n := by
  induction n generalizing t x with
  | zero =>
    cases t with
    | nil => simp [words] at hx
    | tip => simp [words] at hx; simp [hx]
    | fork => exact Bool.noConfusion (show false = true from h)
  | succ n ih =>
    cases t with
    | nil => simp [words] at hx
    | tip => exact Bool.noConfusion (show false = true from h)
    | fork a b =>
    change (safe n a && safe n b && avoid n a a b) = true at h
    simp only [Bool.and_eq_true] at h
    rw [pow_succ]
    rcases mem_fork hx with ⟨i,hi,rfl⟩ | ⟨i,hi,rfl⟩
    · have := ih a h.1.1 hi; simp [push]; omega
    · have := ih b h.1.2 hi; simp [push]; omega
end C49aSunflower.Trie
