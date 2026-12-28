import Test262RegExpClosureStep

/-! Complete effects scripts. Helpers have two primitive arguments and
no use of this. Each statement is interpreted on the state left by the
previous one, including a caught abrupt completion. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.RegExpClosures
open Objects
open Values (Datum)
open StringScripts (World getter)

inductive Statement where
  | binding (name : String) (init : Initializer)
  | update (name : String) (b : Body)
  | command (x : Action)
  | helper (name : String) (first second : Datum)
  | use (r : Request) (goal : Observation)
  | equal (left right : Term)
  deriving Lean.ToExpr

def args (a b : Datum) : Activation := ⟨.undef,[.primitive a,.primitive b]⟩

def step (k : RegExpProtocol.Kind) (run : Runner) (x : Frame) : Statement → Option Frame
  | .binding name init => declare x name init
  | .update name body => replace x name body
  | .command cmd => do
    let (.normal _,h) ← action top x.heap cmd | none
    return {x with heap := h}
  | .helper name a b => do
    let id ← Base.id top x.heap (.named name)
    let (.normal _,h) ← invoke x id (args a b) x.heap | none
    return {x with heap := h}
  | .use r goal => apply k run x r goal
  | .equal lhs rhs => do
    let (l,t) ← term top x.heap lhs
    let (r,u) ← term top t rhs
    if l = r then some {x with heap := u} else none

inductive Step (k : RegExpProtocol.Kind) (spec : Semantics) (x : Frame) :
    Statement → Frame → Prop where
  | binding : declare x name init = some y → Created x init v t → localVar y.heap name = some v →
      Step k spec x (.binding name init) y
  | update : replace x name b = some y → Base.id top x.heap (.named name) = some i →
      x.allocate b = (fn,t) → Objects.Set getter t.heap i RegExpExec.execKey (.object fn)
        (.object i) 3 (.normal true,y.heap) → y.method fn = some b → Step k spec x (.update name b) y
  | command : Acted top x.heap cmd (.normal v,h) → Step k spec x (.command cmd) {x with heap := h}
  | helper : Base.id top x.heap (.named name) = some fn →
      Invoked x fn (args a b) x.heap (.normal v,h) →
      Step k spec x (.helper name a b) {x with heap := h}
  | use : Applied k spec x r goal y → Step k spec x (.use r goal) y
  | equal : term top x.heap lhs = some (v,t) → term top t rhs = some (v,u) →
      Step k spec x (.equal lhs rhs) {x with heap := u}

theorem stepped (sound : Sound run spec) (ok : step k run x s = some y) : Step k spec x s y := by
  cases s with
  | binding =>
    obtain ⟨v,t,_,made,_,read⟩ := declared ok
    exact .binding ok made read
  | update =>
    obtain ⟨i,fn,t,ref,made,write,read⟩ := replaced ok
    exact .update ok ref made write read
  | command =>
    rw [step] at ok
    obtain ⟨⟨code,h⟩,ran,done⟩ := Assign.bind_some_iff.mp ok
    cases code with
    | normal => cases done;exact .command (acted ran)
    | throwValue | typeError => cases done
  | helper =>
    rw [step] at ok
    obtain ⟨i,ref,rest⟩ := Assign.bind_some_iff.mp ok
    obtain ⟨⟨code,h⟩,ran,done⟩ := Assign.bind_some_iff.mp rest
    cases code with
    | normal => cases done;exact .helper ref (invoked ran)
    | throwValue | typeError => cases done
  | use => exact .use (applied sound ok)
  | equal =>
    rw [step] at ok
    obtain ⟨⟨l,t⟩,first,rest⟩ := Assign.bind_some_iff.mp ok
    obtain ⟨⟨r,u⟩,second,done⟩ := Assign.bind_some_iff.mp rest
    dsimp only at done
    split at done
    next same => subst r;cases done;exact .equal first second
    next => cases done

abbrev Program := List Statement

def scriptRun (k : RegExpProtocol.Kind) (run : Runner) : Frame → Program → Option Frame
  | x,[] => some x
  | x,s :: rest => (step k run x s).bind fun t => scriptRun k run t rest

inductive ScriptRun (k : RegExpProtocol.Kind) (spec : Semantics) : Frame → Program → Frame → Prop where
  | nil : ScriptRun k spec x [] x
  | cons : Step k spec x s t → ScriptRun k spec t rest y → ScriptRun k spec x (s :: rest) y

theorem trace (sound : Sound run spec) (ok : scriptRun k run x p = some y) :
    ScriptRun k spec x p y := by
  induction p generalizing x with
  | nil => cases ok;exact .nil
  | cons s rest ih =>
    rw [scriptRun] at ok
    obtain ⟨t,first,last⟩ := Assign.bind_some_iff.mp ok
    exact .cons (stepped sound first) (ih last)

def checkScript (k : RegExpProtocol.Kind) (run : Runner) (p : Program) :=
  (scriptRun k run {} p).isSome

def Verified (k : RegExpProtocol.Kind) (spec : Semantics) (p : Program) :=
  ∃ y, ScriptRun k spec {} p y

theorem verified (sound : Sound run spec) (ok : checkScript k run p = true) :
    Verified k spec p := by
  cases hit : scriptRun k run {} p with
  | none => rw [checkScript,hit] at ok;cases ok
  | some y => exact ⟨y,trace sound hit⟩

end JsProof.Test262.RegExpClosures
