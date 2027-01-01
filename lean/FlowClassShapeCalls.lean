import FlowClassShapePrepare

/-! Dispatch methods on the actual input heap. A setter's store
    changes a live outer binding. A getter returning a function may
    prepare the function subsequently invoked by the same expression. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 10000
namespace JsProof.Test262.ClassShape.ShapeFlow
open Objects
open GeneratorMeta (V key str num flag)
open ObjectBox (World State put)
open AssignmentProperty (Layout declare)
open CompoundAccess (plain)
open SuperMethod.MethodFlow renaming Code → Instruction
open SuperMethod.MethodFlow (Answer Dispatcher)
open Flow.Linear (emit effect machine effect_of_implements sequence fetch insist lookup test)
open ObjectBox (Brand)
open Objects.ClassDefinition (Parent Heritage method)
open Objects.ClassDefinition (Field Pending Captured Filled Interrupted)
open Flow.Linear.Commands (receipt)
open Flow.Linear (isolate isolate_eq Cell)

def execute (body : Code) (args : List V) : Instruction Answer :=
  match body,args with
  | .give n,[] => .done (.normal (num n))
  | .store name,[v] =>
    .read fun h =>
      if (ObjectBox.lookup h name).isSome then
        .write (put h name v) (.done (.normal .undef))
      else .done (.throwValue .undef)
  | .empty,_ => .done (.normal .undef)
  | _,_ => .done (.throwValue .undef)

theorem body_effect (body args h) :
    effect (execute body args) h = some (ClassShape.execute body args h) := by
  cases body with
  | empty => rfl
  | give n => cases args <;> rfl
  | store name =>
    cases args with
    | nil => rfl
    | cons v rest =>
      cases rest with
      | cons => rfl
      | nil =>
        rw [execute,effect,ClassShape.execute]
        cases (ObjectBox.lookup h name).isSome <;> rfl

def invokeBody (s : Scope) : Dispatcher := fun id _ args =>
  match s.find id with
  | none => .done (.throwValue .undef)
  | some entry =>
    if entry.kind = .generator then .done (.throwValue .undef)
    else execute entry.code args

theorem invoke_effect (s id self args h) :
    effect (invokeBody s id self args) h = some (s.calls id self args h) := by
  rw [invokeBody,Scope.calls]
  cases s.find id with
  | none => rfl
  | some entry =>
    dsimp only
    by_cases ready : entry.kind = .generator
    · rw [ite_eq_left ready,ite_eq_left ready]; rfl
    · rw [ite_eq_right ready,ite_eq_right ready]; exact body_effect ..

theorem calls (s : Scope) : Flow.OrdinaryAccess.Dispatches machine (invokeBody s) s.calls := by
  intro id self args h out t
  rw [Flow.Linear.runs_iff,invoke_effect]

def read (s : Scope) (id : ObjectId) (k : Key) : Instruction V :=
  .read fun h =>
  (Flow.OrdinaryAccess.get (invokeBody s) id k (.object id) h.nodes.length).bind fun
    | .normal v => .done v
    | _ => .blocked "abrupt property read"

theorem read_effect (s id k h) : effect (read s id k) h = s.read h id k := by
  rw [read,effect,sequence,effect_of_implements (Flow.OrdinaryAccess.get_iff (calls s) ..),
    Scope.read]
  cases get s.calls h id k (.object id) h.nodes.length with
  | none => rfl
  | some pair => rcases pair with ⟨_|_|_,_⟩ <;> rfl

def invoke (s : Scope) (id : ObjectId) (k : Key) : Instruction V :=
  (read s id k).bind fun
    | .object fn =>
      (invokeBody s fn (.object id) []).bind fun
        | .normal v => .done v
        | _ => .blocked "abrupt method call"
    | _ => .blocked "expected method"

theorem invoke_read (s id k h) : effect (invoke s id k) h = s.invoke h id k := by
  rw [invoke,sequence,read_effect,Scope.invoke]
  cases s.read h id k with
  | none => rfl
  | some pair =>
    rcases pair with ⟨v,t⟩
    cases v with
    | object fn =>
      dsimp only [Option.bind_eq_bind,Option.bind_some]
      rw [sequence,invoke_effect]
      cases s.calls fn (.object id) [] t with
      | mk out u => cases out <;> rfl
    | _ => rfl

def getter (s : Scope) (id : ObjectId) (k : Key) (called : Bool) : Instruction V :=
  if called then invoke s id k else read s id k

theorem getter_effect (s id k called h) :
    effect (getter s id k called) h = s.getter h id k called := by
  cases called with
  | true => exact invoke_read ..
  | false => exact read_effect ..

end JsProof.Test262.ClassShape.ShapeFlow
