import Growth
import Mask

namespace Walk49
open C49aSunflower C49aSunflower.Gluing C49aSunflower.CoreMasks

theorem hit_of_mem {x y z : ℕ} {u v w : List ℕ}
    (hx : x ∈ u) (hy : y ∈ v) (hz : z ∈ w) (h : flowerMask x y z = true) :
    hit u v w = true := by
  simp only [hit,List.any_eq_true]
  exact ⟨x,hx,y,hy,z,hz,h⟩

theorem eq_of_clean {x y z : ℕ} {u : List ℕ}
    (hc : clean u = true) (hx : x ∈ u) (hy : y ∈ u) (hz : z ∈ u)
    (h : flowerMask x y z = true) : x=y ∧ y=z := by
  simp only [clean,List.all_eq_true] at hc
  simpa [h] using hc x hx y hy z hz

theorem decode {d : Book} (hd : shape d) (hs : safe d)
    {i j k a b c : State} (r : allowed i j k) {x y z : Entry}
    (hx : x ∈ pool (d i a)) (hy : y ∈ pool (d j b)) (hz : z ∈ pool (d k c))
    (h : IsInterEq (encode x) (encode y) (encode z)) :
    allowed a b c ∧ (a=b → b=c → i=j ∧ j=k ∧ x=y ∧ y=z) := by
  rcases hs i j k r a b c with hsafe | ht
  · exact ⟨hsafe.1,fun e f => (hsafe.2 ⟨e,f⟩).elim⟩
  rcases x with ⟨X,p,u⟩
  rcases y with ⟨Y,q,v⟩
  rcases z with ⟨Z,t,w⟩
  simp only [pool,Finset.mem_sigma,Finset.mem_product,List.mem_toFinset] at hx hy hz
  have fx := (hd i a).2.1 X hx.1
  have fy := (hd j b).2.1 Y hy.1
  have fz := (hd k c).2.1 Z hz.1
  obtain ⟨hlo,hrest⟩ := split h
  obtain ⟨hmid,hhi⟩ := split hrest
  have low := masked fx.1 fy.1 fz.1 hlo
  have mid := masked (fx.2.2.2.1 p hx.2.1) (fy.2.2.2.1 q hy.2.1) (fz.2.2.2.1 t hz.2.1) hmid
  have high := masked (fx.2.2.2.2 u hx.2.2) (fy.2.2.2.2 v hy.2.2) (fz.2.2.2.2 w hz.2.2) hhi
  have mh := hit_of_mem hx.2.1 hy.2.1 hz.2.1 mid
  have hh := hit_of_mem hx.2.2 hy.2.2 hz.2.2 high
  have test := ht X hx.1 Y hy.1 Z hz.1
  simp only [gate,low,mh,hh,Bool.and_self,ite_true,Bool.and_eq_true,decide_eq_true_eq] at test
  refine ⟨test.1,?_⟩
  intro e f
  have hdiag : (i=j ∧ j=k ∧ X=Y ∧ Y=Z) ∧ clean X.mid = true ∧ clean X.hi = true := by
    simpa [e,f,and_assoc] using test.2
  obtain ⟨⟨ij,jk,xy,yz⟩,m1,m2⟩ := hdiag
  subst Y Z
  obtain ⟨pq,qt⟩ := eq_of_clean m1 hx.2.1 hy.2.1 hz.2.1 mid
  obtain ⟨uv,vw⟩ := eq_of_clean m2 hx.2.2 hy.2.2 hz.2.2 high
  subst q t v w
  exact ⟨ij,jk,rfl,rfl⟩

theorem layer_verified {d : Book} (hd : shape d) (hs : safe d) :
    Layer allowed allowed (family d) := by
  intro i j k r a b c x hx y hy z hz h
  obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hx
  obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp hy
  obtain ⟨t,ht,rfl⟩ := Finset.mem_image.mp hz
  obtain ⟨ha,hdiag⟩ := decode hd hs r hp hq ht h
  refine ⟨ha,?_⟩
  intro ab bc
  obtain ⟨ij,jk,pq,qt⟩ := hdiag ab bc
  exact ⟨ij,jk,congrArg encode pq,congrArg encode qt⟩

theorem counts_verified {d : Book} (hd : shape d) (hs : safe d) (i a : State) :
    (family d i a).card = M i a := by
  have inj : Set.InjOn encode (↑(pool (d i a)) : Set Entry) := by
    intro p hp q hq h
    have he : IsInterEq (encode p) (encode q) (encode q) := by rw [h]; exact ⟨rfl,rfl⟩
    exact ((decode hd hs (diag i) hp hq hq he).2 rfl rfl).2.2.1
  rw [family, Finset.card_image_iff.mpr inj,pool,Finset.card_sigma,← (hd i a).2.2,
    ← List.sum_toFinset _ (hd i a).1]
  apply Finset.sum_congr rfl
  intro x hx
  have f := (hd i a).2.1 x (List.mem_toFinset.mp hx)
  simp only [Finset.card_product,List.toFinset_card_of_nodup f.2.1,List.toFinset_card_of_nodup f.2.2.1]

theorem of_book {d : Book} (hd : shape d) (hs : safe d) :
    q < sunflowerCapacity ∧
    ∀ᶠ n : ℕ in Filter.atTop, q ^ n < (maxSunflowerFree n : ℝ) :=
  capacity (by simp [Grid]) (family d) (layer_verified hd hs) (counts_verified hd hs)

#print axioms of_book
end Walk49
