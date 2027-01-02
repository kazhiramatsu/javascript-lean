import JModelSeries

/-!
A traversal returning a row for every input has two observable lists.
Check both projections of one run, preserving the order of outputs even
when distinct calls consume equal inputs. The second pass can inspect
the resulting rows on one unchanged store.
-/
set_option Elab.async false
set_option autoImplicit false
namespace JsProof.JSCert.Registered.Series
variable {H L V : Type} {s t : H} {x : L} {xs ys : List L} {vs : List V}
  {f : H → L → V → H → Prop} {probe : H → L → Prop}

def Rows (step : H → L → V → H → Prop) (a : H) (input : List L) (b : H) (output : List V) :=
  ∃ events, events.map Prod.fst = input ∧ events.map Prod.snd = output ∧
    Path (fun h point endHeap => step h point.1 point.2 endHeap) a events b

theorem rows_empty : Rows f s [] t vs ↔ s = t ∧ vs = [] := by
  constructor
  · rintro ⟨points,i,o,run⟩
    cases points with
    | nil => exact ⟨empty.mp run,o.symm⟩
    | cons => cases i
  · rintro ⟨rfl,rfl⟩
    exact ⟨[],rfl,rfl,empty.mpr rfl⟩

theorem rows_cons :
    Rows f s (x::xs) t vs ↔ ∃ u y tail, f s x y u ∧ Rows f u xs t tail ∧ vs = y :: tail := by
  constructor
  · rintro ⟨points,i,o,run⟩
    cases points with
    | nil => cases i
    | cons pt rest =>
      obtain ⟨a,b⟩ := pt
      obtain ⟨rfl,rfl⟩ := List.cons.inj i
      obtain ⟨u,first,last⟩ := cons.mp run
      exact ⟨_,_,_,first,⟨rest,rfl,rfl,last⟩,o.symm⟩
  · rintro ⟨u,y,tail,first,⟨rest,rfl,rfl,last⟩,rfl⟩
    exact ⟨(x,y)::rest,rfl,rfl,cons.mpr ⟨u,first,last⟩⟩

theorem rows_split :
    Rows f s (xs ++ ys) t vs ↔
    ∃ u front back, Rows f s xs u front ∧ Rows f u ys t back ∧ vs = front ++ back := by
  induction xs generalizing s vs with
  | nil =>
    constructor
    · exact fun r => ⟨s,[],_,rows_empty.mpr ⟨rfl,rfl⟩,r,rfl⟩
    · rintro ⟨u,front,back,xs,ys,rfl⟩
      obtain ⟨rfl,rfl⟩ := rows_empty.mp xs
      exact ys
  | cons x rest ih =>
    rw [List.cons_append,rows_cons]
    constructor
    · rintro ⟨h,y,tail,move,more,rfl⟩
      obtain ⟨u,left,right,first,last,rfl⟩ := ih.mp more
      exact ⟨u,y::left,right,rows_cons.mpr ⟨h,y,_,move,first,rfl⟩,last,rfl⟩
    · rintro ⟨u,left,right,first,last,rfl⟩
      obtain ⟨h,y,tail,move,more,rfl⟩ := rows_cons.mp first
      exact ⟨h,y,_,move,ih.mpr ⟨u,_,_,more,last,rfl⟩,rfl⟩

def Inspect (check : H → L → Prop) (a : H) (input : List L) :=
  Path (fun h item z => check h item ∧ h = z) a input a

theorem inspect_empty : Inspect probe s [] :=
  empty.mpr rfl

theorem inspect_cons :
    Inspect probe s (x :: xs) ↔ probe s x ∧ Inspect probe s xs := by
  unfold Inspect
  rw [cons]
  constructor
  · rintro ⟨u,⟨ok,rfl⟩,rest⟩
    exact ⟨ok,rest⟩
  · exact fun ⟨checked,rest⟩ => ⟨s,⟨checked,rfl⟩,rest⟩

theorem inspect_each : Inspect probe s xs ↔ ∀ x ∈ xs, probe s x := by
  induction xs with
  | nil => exact ⟨fun _ _ h => (by cases h),fun _ => inspect_empty⟩
  | cons x rest ih =>
    rw [inspect_cons,ih]
    constructor
    · rintro ⟨head,more⟩ y isin
      cases isin with
      | head => exact head
      | tail _ mem => exact more _ mem
    · exact fun all => ⟨all _ (.head _),fun _ isin => all _ (.tail _ isin)⟩

end JsProof.JSCert.Registered.Series
