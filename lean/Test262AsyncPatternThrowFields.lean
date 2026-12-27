import Test262AsyncPatternThrowAbrupt

/-! Object patterns without rest. An exception identifies the first
    failing field, the precise phase within it, and the final store. -/
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.Test262.AsyncPatternThrow
open Destructuring (Action BindValue Pattern keyOf property commands Sequence bindProperties)

abbrev Entry := Destructuring.Property × Pattern

def process (bind : BindValue) (input : Val) (item : Entry) : Action Unit := do
  let key ← keyOf item.1
  let value ← property input key
  bind item.2 value

def fieldList (xs : List Entry) := xs.map fun item => Pattern.property item.1 item.2

theorem fields_eq (bind : BindValue) (input : Val) (xs : List Entry)
    (seen : List Destructuring.Key) (s : Store) :
    (bindProperties bind input (fieldList xs) seen).run s =
      (commands (process bind input) xs).run s := by
  induction xs generalizing seen s with
  | nil => rfl
  | cons item rest ih =>
    change (bindProperties bind input (.property item.1 item.2 :: fieldList rest) seen).run s = _
    rw [bindProperties,commands,process,bind_run_assoc]
    apply bind_run_congr
    intro key middle
    rw [bind_run_assoc]
    apply bind_run_congr
    intro v last
    apply bind_run_congr
    intro _ t
    exact ih _ _

def FieldFault (bind : BindValue) (input : Val) (item : Entry) (s : Store)
    (e : Runtime.Error) (t : Store) : Prop :=
  (keyOf item.1).run s = some (.error e,t) ∨
  ∃ key u, (keyOf item.1).run s = some (.ok key,u) ∧
     ((property input key).run u = some (.error e,t) ∨
      ∃ value m, (property input key).run u = some (.ok value,m) ∧
        (bind item.2 value).run m = some (.error e,t))

theorem process_iff {bind : BindValue} {input : Val} {item : Entry}
    {s t : Store} {e : Runtime.Error} :
    (process bind input item).run s = some (.error e,t) ↔ FieldFault bind input item s e t := by
  rw [process,abrupt_iff,FieldFault]
  constructor
  · rintro (failed|⟨key,u,read,next⟩)
    · exact .inl failed
    · exact .inr ⟨key,u,read,abrupt_iff.mp next⟩
  · rintro (failed|⟨key,u,read,next⟩)
    · exact .inl failed
    · exact .inr ⟨key,u,read,abrupt_iff.mpr next⟩

theorem first_field_iff {bind : BindValue} {input : Val} {xs : List Entry}
    {seen : List Destructuring.Key} {s t : Store} {e : Runtime.Error} :
    (bindProperties bind input (fieldList xs) seen).run s = some (.error e,t) ↔
    ∃ before item after u, xs = before ++ item :: after ∧
      Sequence (process bind input) s before u ∧ FieldFault bind input item u e t := by
  rw [fields_eq,seq_abrupt_iff]
  constructor
  · rintro ⟨pre,x,post,u,eq,steps,bad⟩
    exact ⟨pre,x,post,u,eq,steps,process_iff.mp bad⟩
  · rintro ⟨pre,x,post,u,eq,steps,bad⟩
    exact ⟨pre,x,post,u,eq,steps,process_iff.mpr bad⟩

theorem skip_after_fault {bind : BindValue} {input : Val} {pre : List Entry} {item : Entry}
    {s u t : Store} {e : Runtime.Error} (steps : Sequence (process bind input) s pre u)
    (failed : FieldFault bind input item u e t) (after : List Entry) :
    (bindProperties bind input (fieldList (pre ++ item :: after)) []).run s = some (.error e,t) :=
  first_field_iff.mpr ⟨pre,item,after,u,rfl,steps,failed⟩

end JsProof.Test262.AsyncPatternThrow
