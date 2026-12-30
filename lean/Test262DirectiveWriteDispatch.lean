import Test262DirectiveWriteMissing

/-!
Ordinary accessors are installed with descriptor defaults. The call trace
records the original receiver and all actual arguments, including the one
supplied to a zero-parameter setter. A missing action marks the result
unsupported and can never be counted as the expected exception.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.DirectiveWrite
open JsProof.Values (Text)
open JsProof.Objects
open JsProof.Test262.Runtime (Lexeme)
open WhiteLex (Tokens Token string take different)
open Directive (Body effective localMode key number)

inductive Action where
  | direct | getter | setter | ignored | duplicate
  deriving Repr, Lean.ToExpr, DecidableEq

def dataName := key "data"
def acc := key "accProperty"
def text (v : String) := Objects.Value.primitive (.text ((bytes v).map Char.toNat))
def old := text "data"
def next := text "overrideData"

def Action.globals : Action → Object
  | .setter => {properties := [(dataName,TopLevel.varProperty old)]}
  | .duplicate => {properties := [(dataName,TopLevel.varProperty .undef)]}
  | _ => {}

def Action.fields : Action → Properties.Fields
  | .direct => {}
  | .getter => {getter := some (some 2)}
  | _ => {setter := some (some 2)}

def Action.target : Action → Object
  | .direct => {}
  | .getter => {properties := [(acc,.accessor (some 2) none false false)]}
  | _ => {properties := [(acc,.accessor none (some 2) false false)]}

theorem installed (a : Action) (call : a ≠ .direct) :
    Properties.Applied {} acc a.fields a.target := by
  apply Properties.define_iff.mp
  cases a <;> first | rfl | exact (call rfl).elim

def start (a : Action) : World := ⟨[a.globals,a.target,{},proto,{}],{}⟩

def repeated : Object :=
  (({} : Object).put (key "a") (.fresh (number 1))).put (key "a") (.fresh (number 2))

theorem duplicate : repeated.own (key "a") = some (.fresh (number 2)) ∧
    repeated.creationOrder = [key "a"] := ⟨rfl,rfl⟩

def save (h : World) (v : V) : Option (Outcome Memory V) := do
  let (.normal true,t) ← set noAccessor h 0 dataName v (.object 0) h.nodes.length | none
  return (.normal .undef,t)

/-- In the zero-parameter setter, return 11 executes only if PutValue
succeeds. OrdinarySet then discards this return value. -/
def later (a : Action) (h : World) (arg : V) : Option (Outcome Memory V) :=
  match a with
  | .direct => some (.normal .undef,h)
  | .getter | .ignored => some (.normal (number 11),h)
  | .setter => save h arg
  | .duplicate => save (h.allocate repeated).2 arg

def body (a : Action) (strict : Bool) (h : World) (arg : V) : Option (Outcome Memory V) :=
  if a = .duplicate then later a h arg
  else Compound.chain (put strict h) fun _ t => later a t arg

def entered (h : World) (e : Event) :=
  {h with extra := {h.extra with events := h.extra.events ++ [e]}}

def dispatch (a : Action) (strict : Bool) : Calls Memory := fun fn self args h =>
  let t := entered h ⟨fn,self,args⟩
  match body a strict t (args.headD .undef) with
  | some outcome => outcome
  | none => noAccessor fn self args t

def execute (a : Action) (strict : Bool) : Option (Outcome Memory V) :=
  let h := start a
  match a with
  | .direct => body a strict h .undef
  | .getter => get (dispatch a strict) h 1 acc (.object 1) 1
  | _ =>
    (set (dispatch a strict) h 1 acc next (.object 1) 1).map
      (fun result => strictResult next result)

def event (a : Action) : Event :=
  ⟨2,.object 1,if a = .getter then [] else [next]⟩

def called (a : Action) : World :=
  if a = .direct then start a else entered (start a) (event a)

theorem resolved (a : Action) (strict : Bool) :
    Compound.Env.Resolves (context strict) (called a) scope (.normal none,called a) := by
  apply Compound.Env.resolve_iff.mp
  cases a <;> rfl

theorem global_step (a : Action) :
    Set noAccessor (called a) 0 target nilValue (.object 0) (called a).nodes.length
      (.normal true,(called a).setNode 0 (a.globals.put target (.fresh nilValue))) := by
  apply set_iff.mpr
  cases a <;> rfl

end JsProof.Test262.DirectiveWrite
