import Profile11

namespace E552.Counting

/-- Keep the first k-c lines of each class. The lines themselves are unchanged. -/
theorem trim {k c B b t : Nat} {H : Rows} (h : Reserve.Profile k c B b t H)
    (Bb : B<b) (bc : b<c) : Frame.Classes (k^2) (k-c) (2*(c-(B+(c-b)))) H := by
  obtain ⟨_,_,_,_,_,C,F,W,nc,lc,lf,v,dis,_⟩ := h
  let T := fun i => (F i).take (k-c)
  have sub (i) : (T i).Sublist (F i) := List.take_sublist _ _
  have all (L : List Nat) : (L.flatMap T).Sublist (L.flatMap F) := by
    induction L with
    | nil => exact List.Sublist.refl _
    | cons a L ih =>
      rw [List.flatMap_cons,List.flatMap_cons]
      exact (sub a).append ih
  have inc := (all C).subset
  refine ⟨C,T,W,nc,by omega,(all C).nodup v.1,?_,?_,?_,?_⟩
  · intro i hi
    rw [show T i = (F i).take (k-c) from rfl,List.length_take,lf i hi]
    omega
  · intro i hi
    obtain ⟨n,w,l,g⟩ := v.2.1 i (inc hi)
    exact ⟨n,w,by omega,g⟩
  · exact fun a ha i hi j hj => dis a ha i ((sub a).subset hi) j ((sub a).subset hj)
  · exact fun i hi j hj => v.2.2 i (inc hi) j (inc hj)

#print axioms trim
end E552.Counting
