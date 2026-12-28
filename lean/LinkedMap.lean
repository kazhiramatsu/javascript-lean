import LinkedAliases

/-!
A pointwise refinement for the ordinary dense-array case of
ECMA-262 §23.1.3.21. The visit order and early termination are defined
independently of the contracts and the search procedure.
-/

set_option backward.match.sparseCases false
set_option maxRecDepth 24000
set_option maxHeartbeats 9000000

namespace JsProof.Linked

/-- For a fixed callback the pointwise proof obligation is an ordinary
unary call. Its formal denotes one array element. It has no independent
caller-visible precondition. -/
structure Mapping where
  name : String
  offset : Nat
  param : String
  receiver : Nat
  target : String
  argument : Nat
  kind : Kind
  post : Formula
  imported : String
  aliases : List Alias
  callback : String
  deriving Repr, Lean.ToExpr

def Mapping.point (m : Mapping) : Function :=
  ⟨⟨m.name,m.offset,true,[m.param],.call m.target m.argument [.var m.param m.receiver]⟩,
    [m.kind],.lit (.boolean true),.ret m.post⟩

namespace DenseMap

/-- The input is an ordinary dense array in a realm with the original
map and default species. The callback fragment has no this, arguments,
rest or default parameters, and cannot alter the array or its length. -/
inductive Argument where
  | scalar (v : Value)
  | index (i : Nat)
  | array (source : List Value)

/-- A primitive local environment can only represent a consumed scalar.
Unread trailing actuals never need to be converted. -/
def bind : List String → List Argument → Option Env
  | [],_ => some []
  | x::xs,.scalar v::rest => return (x,v)::(← bind xs rest)
  | _,_ => none

def actuals (xs : List Value) (i : Nat) (x : Value) : List Argument :=
  [.scalar x,.index i,.array xs]

theorem project (formal : String) (xs : List Value) (i : Nat) (x : Value) :
    bind [formal] (actuals xs i x) = some [(formal,x)] := rfl

structure Visit where
  index : Nat
  element : Value
  calls : History

inductive Output where
  | normal (items : List Value)
  | rangeError

def invoke (f : Function) (xs : List Value) (i : Nat) (x : Value) : Option State := do
  let env ← bind f.params (actuals xs i x)
  return .eval env f.body [] [⟨f.name,[x]⟩]

inductive Walk (p : Program) (f : Function) (source : List Value) :
    Nat → List Value → Output → List Visit → Prop where
  | nil : Walk p f source i [] (.normal []) []
  | next : invoke f source i x = some s → Exec p s (.ret y) tr →
      Walk p f source (i+1) xs (.normal ys) rest →
      Walk p f source i (x::xs) (.normal (y::ys)) (⟨i,x,tr⟩::rest)
  | stop : invoke f source i x = some s → Exec p s .rangeError tr →
      Walk p f source i (x::xs) .rangeError [⟨i,x,tr⟩]
  | propagate : invoke f source i x = some s → Exec p s (.ret y) tr →
      Walk p f source (i+1) xs .rangeError rest →
      Walk p f source i (x::xs) .rangeError (⟨i,x,tr⟩::rest)

variable {p : Program} {m : Mapping} {f : Function} {x : Value}
  {xs whole : List Value} {i : Nat} {tr : History} {out : Completion}

structure Resolved (p : Program) (m : Mapping) (f : Function) : Prop where
  lookupTarget : lookup p m.target = some f
  name : f.name = m.target
  unary : ∃ arg, f.params = [arg]
  input : f.domain = [m.kind]
  ready : Alias.available [m.imported] m.aliases m.callback = true

theorem dispatch (r : Resolved p m f) (source : List Value) (i : Nat) (x : Value) :
    invoke f source i x = some (enter f [x] [] []) := by
  obtain ⟨arg,h⟩ := r.unary
  unfold invoke enter
  rw [h,project]
  rfl

theorem prefixCall (r : Resolved p m f) (x : Value) :
    Path p (start m.point [x]) (enter f [x] [] []) := by
  refine .more (.firstArg r.lookupTarget) (.more (.var ?_) (.more .enterBody .refl))
  change [(m.param,x)].lookup m.param = some x
  rw [List.lookup]
  have self : (m.param == m.param) = true := decide_eq_true rfl
  rw [self]

def singletonOutput : Completion → Output
  | .ret y => .normal [y]
  | .rangeError => .rangeError

theorem single (r : Resolved p m f) (finished : Exec p (start m.point [x]) out tr) :
    Walk p f [x] 0 [x] (singletonOutput out)
      [⟨0,x,tr⟩] := by
  have ran := prefix_exec (prefixCall r x) finished
  cases out with
  | ret y => exact .next (dispatch r _ _ _) ran .nil
  | rangeError => exact .stop (dispatch r _ _ _) ran

theorem deterministic {a b : Output} {one two : List Visit}
    (first : Walk p f whole i xs a one) (second : Walk p f whole i xs b two) :
    a = b ∧ one = two := by
  induction first generalizing b two with
  | nil => cases second; exact ⟨rfl,rfl⟩
  | next entry done _ ih | propagate entry done _ ih =>
    cases second with
    | stop entry' done' =>
      cases Option.some.inj (entry.symm.trans entry')
      cases (JsProof.deterministic done done').1
    | next entry' done' tail | propagate entry' done' tail =>
      cases Option.some.inj (entry.symm.trans entry')
      obtain ⟨eq,heq⟩ := JsProof.deterministic done done'
      cases eq
      cases heq
      obtain ⟨same,hist⟩ := ih tail
      cases same <;> cases hist <;> exact ⟨rfl,rfl⟩
  | stop entry done =>
    cases second with
    | stop entry' done' =>
      cases Option.some.inj (entry.symm.trans entry')
      cases (JsProof.deterministic done done').2
      exact ⟨rfl,rfl⟩
    | next entry' done' _ | propagate entry' done' _ =>
      cases Option.some.inj (entry.symm.trans entry')
      cases (JsProof.deterministic done done').1

end DenseMap

end JsProof.Linked
