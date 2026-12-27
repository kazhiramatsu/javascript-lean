import Test262ClassEvalContext

/-!
PerformEval on the accepted inner grammar. A rejected eval carries
a proof of the specific contextual violation. Compilation precedes every
statement, including the optional marker assignment. Construction and
the later call sites use one eval site with a marker initially false.
Compilation of strings is allowed by the host.
-/
set_option backward.match.sparseCases false

namespace JsProof.Test262.Classes.FieldEval
open Values Objects

inductive Point where
  | field | constructor | method | publicCall
  deriving Repr, DecidableEq

inductive Reply (p : Payload) (α : Type) where
  | normal (result : α) (flag : Bool)
  | syntaxError (point : Point) (why : Feature) (evidence : Violation p.context p.code why)
  | typeError (flag : Bool)

def Reply.flag : Reply p α → Bool
  | .normal _ b | .typeError b => b
  | .syntaxError .. => false

def Reply.map (f : α → β) : Reply p α → Reply p β
  | .normal v b => .normal (f v) b
  | .typeError b => .typeError b
  | .syntaxError point why evidence => .syntaxError point why evidence

def Reply.bind (out : Reply p α) (k : α → Bool → Option (Reply p β)) : Option (Reply p β) :=
  match out with
  | .normal v b => k v b
  | .typeError b => some (.typeError b)
  | .syntaxError point why evidence => some (.syntaxError point why evidence)

def Reply.rejected : Reply p α → Option (Point × Feature)
  | .syntaxError point why _ => some (point,why)
  | _ => none

theorem Reply.rejection {p : Payload} {α} {r : Reply p α} {point why}
    (ok : r.rejected = some (point,why)) :
    checkSyntax p.context p.code = some why ∧ r.flag = false := by
  cases r with
  | syntaxError phase feature violation =>
    cases ok
    exact ⟨(syntax_iff _ _ _).mpr violation,rfl⟩
  | _ => cases ok

theorem Reply.early {p : Payload} {α β} (k : α → Bool → Option (Reply p β))
    (whereSeen : Point) (reason : Feature) (bad : Violation p.context p.code reason) :
    (Reply.syntaxError whereSeen reason bad : Reply p α).bind k =
      some (.syntaxError whereSeen reason bad) := rfl

inductive Product where
  | data (d : Datum)
  | closure (context : Context) (term : Leaf)
  deriving Repr

-- Only ordinary inherited properties with names excluded by Realm.names
-- are omitted from this view. The admitted key has no descriptor on that
-- prototype. The field has not been defined on the empty base class.
def view : Heap Unit :=
  {nodes := [{},{prototype := some 0},{prototype := some 1}],extra := ()}

def inheritedValue (key : Text) : Option Datum := do
  let some base := (← view.node 1).prototype | none
  let (.normal (.primitive d),_) ←
    Objects.get (fun _ _ _ h => (.typeError,h)) view base (.string key) (.object 2)
      view.nodes.length | none
  return d

theorem missing_parent_key (key : Text) : inheritedValue key = some .undef := rfl

def Leaf.eval (setup : Setup) (ctx : Context) : Leaf → Option Datum
  | .arguments => if ctx.inField then none else setup.argument
  | .newTarget => if ctx.inFunction then some .undef else none
  | .superProperty key => if ctx.inMethod then inheritedValue key else none
  | .superCall _ => none

def result (setup : Setup) (ctx : Context) : Term → Option Product
  | .immediate t => (t.eval setup ctx).map Product.data
  | .arrow t => some (.closure (Scope.lexical (.binding ctx)).thisContext t)

def perform (setup : Setup) (p : Payload) (site : Point) : Option (Reply p Product) :=
  match ok : checkSyntax p.context p.code with
  | some why => some (.syntaxError site why ((syntax_iff _ _ _).mp ok))
  | none => do
    let v ← result setup p.context p.code.term
    return .normal v p.code.write

theorem perform_normal {setup p site v written} :
    perform setup p site = some (.normal v written) ↔
      (∀ why, ¬ Violation p.context p.code why) ∧
      result setup p.context p.code.term = some v ∧ written = p.code.write := by
  rw [← clean_iff,perform]
  split
  · rename_i err bad
    constructor
    · intro h; cases h
    · intro ok; rw [bad] at ok; cases ok.1
  · rename_i clean
    constructor
    · intro ok
      obtain ⟨value,out,ok⟩ := splitBind ok
      cases ok
      exact ⟨clean,out,rfl⟩
    · rintro ⟨_,done,rfl⟩
      rw [done]
      rfl

theorem perform_error {setup p site why} :
    (∃ out, perform setup p site = some out ∧ out.rejected = some (site,why)) ↔
      Violation p.context p.code why := by
  constructor
  · rintro ⟨_,_,failure⟩
    exact (syntax_iff _ _ _).mp (Reply.rejection failure).1
  · intro violation
    rw [perform]
    split
    · rename_i err bad
      have eq := (syntax_iff _ _ _).mpr violation
      rw [bad] at eq
      cases eq
      exact ⟨_,rfl,rfl⟩
    · rename_i clean
      exact False.elim ((clean_iff _ _).mp clean _ violation)

theorem new_target_direct (s : Setup) :
    Leaf.eval s initializer .newTarget = some .undef := rfl

theorem super_reference (s : Setup) (name : Text) :
    Leaf.eval s initializer (.superProperty name) = some .undef := rfl

theorem global_arguments (s : Setup) :
    Leaf.eval s global .arguments = s.argument := rfl

def Product.call (product : Product) (setup : Setup) (p : Payload) (flag : Bool) :
    Option (Reply p Product) :=
  match product with
  | .data _ => some (.typeError flag)
  | .closure ctx body => do
    let d ← body.eval setup ctx
    return .normal (.data d) flag

theorem arrow_call {s ctx value} {body : Leaf} (p : Payload) (flag : Bool)
    (ran : body.eval s ctx = some value) :
    Product.call (.closure ctx body) s p flag = some (.normal (.data value) flag) := by
  rw [Product.call,ran]
  rfl
end JsProof.Test262.Classes.FieldEval
