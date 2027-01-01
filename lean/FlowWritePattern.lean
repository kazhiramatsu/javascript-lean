import FlowWriteReference

/-!
An assignment keeps the outer reference and the iterator position in
separate continuations. Rest, skipped elements and computed property
names all evaluate their operands in the source order.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.Test262.AssignmentComposition
open Destructuring
open Destructuring.Write (Destination)
open BindingComposition (Code machine Exact next atomStep atomic value chain unavailable)

open BindingComposition (protecting protect_exact closed)
variable {g : Compile} {f : BindValue}

def items (d : Bool) (recur : Compile) : List Pattern → Cursor → Code Unit
  | [], c => .send (.finish c (.ok ()))
  | [.rest p], c =>
    next (beforeStep d p c) fun to =>
      next (atomStep (restValues c)) fun vs =>
        next (atomStep (allocate (.array vs))) fun a => deliver recur a to
  | .hole :: ps, c =>
    next (atomStep (readItem false c)) fun pair => items d recur ps pair.2
  | p :: ps, c =>
    next (beforeStep d p c) fun to =>
      next (atomStep (readItem true c)) fun pair =>
        protecting pair.2 (deliver recur pair.1 to) (items d recur ps pair.2)

theorem items_exact (d : Bool) (inner : Aligned g f) (ps : List Pattern) (c : Cursor) :
    Exact machine (items d g ps c) (Write.consume d f ps c) := by
  induction ps generalizing c with
  | nil => exact closed c (.ok ())
  | cons p ps ih =>
    cases p with
    | hole =>
      rw [items,Write.consume]
      apply chain (atomic _)
      rintro ⟨_,_⟩
      exact ih _
    | rest target =>
      cases ps with
      | nil =>
        rw [items,Write.consume]
        exact chain (before_exact _ _ _) fun _ => chain (atomic _) fun _ =>
          chain (atomic _) fun _ => deliver_exact inner _ _
      | cons =>
        apply chain (before_exact _ _ _)
        intro _
        apply chain (atomic _)
        rintro ⟨_,_⟩
        exact protect_exact _ closed (deliver_exact inner _ _) (ih _)
    | _ =>
      apply chain (before_exact _ _ _)
      intro _
      apply chain (atomic _)
      rintro ⟨_,_⟩
      exact protect_exact _ closed (deliver_exact inner _ _) (ih _)

def fields (d : Bool) (recur : Compile) (v : Destructuring.Value) :
    List Pattern → List Key → Code Unit
  | [], _ => .done (.ok ())
  | [.rest p], seen =>
    next (save d p) fun to =>
      next (atomStep (Write.copySource v seen)) fun obj => deliver recur obj to
  | .property prop p :: ps, seen =>
    next (atomStep (keyOf prop)) fun k =>
      next (save d p) fun to =>
        next (atomStep (Write.sourceRead v k)) fun item =>
          next (deliver recur item to) fun _ => fields d recur v ps (k :: seen)
  | _, _ => .blocked "unexpected object target"

theorem fields_exact (d : Bool) (inner : Aligned g f) (v : Destructuring.Value)
    (ps : List Pattern) (seen : List Key) :
    Exact machine (fields d g v ps seen) (Write.properties d f v ps seen) := by
  induction ps generalizing seen with
  | nil => exact value ()
  | cons p ps ih =>
    cases p with
    | property prop target =>
      rw [fields,Write.properties]
      exact chain (atomic _) fun _ => chain (save_exact _ _) fun _ =>
        chain (atomic _) fun _ => chain (deliver_exact inner _ _) fun _ => ih _
    | rest target =>
      cases ps with
      | nil =>
        rw [fields,Write.properties]
        exact chain (save_exact _ _) fun _ => chain (atomic _) fun _ =>
          deliver_exact inner _ _
      | cons => exact unavailable
    | _ => exact unavailable

def pattern (d : Bool) : Nat → Compile
  | 0, _, _ => .blocked "pattern budget"
  | _+1, .bind x, v =>
    next (atomStep (Write.resolve d x)) fun r => atomStep (Write.put v r)
  | _+1, .fallback (.bind x) init, v =>
    next (atomStep (Write.resolve d x)) fun r =>
      next (atomStep (choose (.bind x) init v)) fun y => atomStep (Write.put y r)
  | n+1, .fallback p init, v =>
    next (atomStep (choose p init v)) (pattern d n p)
  | n+1, .array ps, v => next (atomStep (acquire v)) (items d (pattern d n) ps)
  | n+1, .object ps, v =>
    match v with
    | .undef | .null => atomStep (failWith .typeError)
    | _ => fields d (pattern d n) v ps []
  | _+1, _, _ => .blocked "unexpected assignment target"

theorem pattern_exact (d : Bool) (n : Nat) : Aligned (pattern d n) (Write.write d n) := by
  induction n with
  | zero => intro p v; exact unavailable
  | succ n ih =>
    intro p v
    cases p with
    | bind x => exact chain (atomic _) fun _ => atomic _
    | fallback target init =>
      cases target with
      | bind x =>
        exact chain (atomic _) fun _ => chain (atomic _) fun _ => atomic _
      | _ => exact chain (atomic _) (ih _)
    | array ps =>
      rw [pattern,Write.write]
      exact chain (atomic _) (items_exact d ih ps)
    | object ps =>
      cases v <;> first | exact atomic _ | exact fields_exact d ih _ _ _
    | _ => exact unavailable

def assign (d : Bool) (p : Pattern) (rhs : Destructuring.Expr) : Code Destructuring.Value :=
  next (atomStep (expression "" rhs)) fun v =>
    next (pattern d 24 p v) fun _ => .done (.ok v)

theorem assign_exact (d : Bool) (p : Pattern) (rhs : Destructuring.Expr) :
    Exact machine (assign d p rhs) (Write.assign d p rhs) := by
  rw [assign,Write.assign,Write.pattern]
  exact chain (atomic _) fun v => chain (pattern_exact d 24 p v) fun _ => value v

theorem assign_result {d p rhs s v t} :
    Flow.Runs machine (assign d p rhs) s (.ok v) t ↔
      ∃ u, (expression "" rhs).run s = some (.ok v,u) ∧
        Flow.Runs machine (pattern d 24 p v) u (.ok ()) t := by
  rw [assign_exact, Write.assign_normal_iff]
  exact exists_congr fun _ => and_congr_right fun _ => (pattern_exact d 24 p v).symm

end JsProof.Test262.AssignmentComposition
