import Test262RegExpSubclassCallback

/-! Factor one scheduled event into preparation, invocation and
observations. Each cut transports the entire ordinary heap and iterator
cursor. An empty schedule remains a no-op. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.RegExpSubclassCallback.Phases
open Objects
open Values (Text)
open RegExpSubclass (Scene Row Frame)
open RegExpSubclass.ForOf (Event run)

structure Request where
  ident : ObjectId
  flags : Text
  code : RegExpGlobalNamed.Program
  boxed : ObjectId
  log : ObjectId
  fn : ObjectId
  index : Nat
  row : Row
  goal : Goal
  deriving Lean.ToExpr

def Request.frame (r : Request) : Frame := ⟨r.ident,r.flags,r.code⟩

def Request.binding (r : Request) (strict : Bool) : Binding :=
  ⟨strict,r.log,r.fn,r.row.replacement⟩

abbrev Start := Scene × Option Request
abbrev Result := Scene × Option (Request × Text)

def beginStep (strict : Bool) (thrown : Text) (w : Scene) (xs : List (Event Goal)) :
    Option Start := do
  match xs with
  | .item nested g r :: _ =>
    let (i,t) ← RegExpSubclass.pull w
    let h ← RegExpSubclass.unpack nested r t.heap i
    if RegExpSubclass.valid r w.cursor.index then
      let (x,u) ← RegExpSubclass.create r.pattern r.flags h
      let env ← prepare strict r u
      return ({t with heap := env.heap}, some ⟨x.id,x.originalFlags,x.pattern,env.boxed,
        env.binding.log,env.binding.function,w.cursor.index,r,g⟩)
    else none
  | _ => return (← run (call strict thrown) w (xs.take 1),none)

def invokeStep (strict : Bool) (thrown : Text) : Start → Option Result
  | (t,none) => some (t,none)
  | (t,some r) => do
    let (v,h) ← RegExpSubclass.invoke (methods thrown (r.binding strict)) r.frame
      (.object r.boxed) (.object r.fn) t.heap
    return ({t with heap := h},some (r,v))

def endStep (strict : Bool) : Result → Option Scene
  | (t,none) => some t
  | (t,some (r,v)) => do
    let h ← inspect r.goal r.index r.row (r.binding strict) v t.heap
    return {t with heap := h}

variable {strict : Bool} {thrown : Text} {w t : Scene} {a : Start} {b : Result}
  {xs : List (Event Goal)}

theorem skipped (first : (do
    return (← run (call strict thrown) w (xs.take 1),none)) = some a)
    (second : invokeStep strict thrown a = some b)
    (last : endStep strict b = some t) :
    run (call strict thrown) w (xs.take 1) = some t := by
  obtain ⟨u,ran,ok⟩ := Assign.bind_some_iff.mp first
  cases ok
  cases second
  cases last
  exact ran

theorem connected (first : beginStep strict thrown w xs = some a)
    (second : invokeStep strict thrown a = some b)
    (last : endStep strict b = some t) :
    run (call strict thrown) w (xs.take 1) = some t := by
  cases xs with
  | nil => exact skipped first second last
  | cons e es =>
    cases e with
    | enter | finish => exact skipped first second last
    | item nested g r =>
      rw [beginStep] at first
      obtain ⟨⟨_,_⟩,pulled,rest⟩ := Assign.bind_some_iff.mp first
      obtain ⟨_,bound,rest⟩ := Assign.bind_some_iff.mp rest
      dsimp only at rest
      split at rest
      next good =>
        obtain ⟨⟨x,u⟩,fresh,more⟩ := Assign.bind_some_iff.mp rest
        obtain ⟨env,ready,done⟩ := Assign.bind_some_iff.mp more
        cases done
        obtain ⟨_,⟨_,sameEq,replaceEq⟩,_⟩ := prepared ready
        have eq : Binding.mk strict env.binding.log env.binding.function r.replacement =
            env.binding := by rw [← sameEq, ← replaceEq]
        rw [invokeStep] at second
        obtain ⟨⟨v,h⟩,sent,ok⟩ := Assign.bind_some_iff.mp second
        cases ok
        rw [endStep] at last
        obtain ⟨_,observed,ok⟩ := Assign.bind_some_iff.mp last
        cases ok
        dsimp only [Request.binding,Request.frame] at sent observed
        rw [eq] at sent observed
        rw [List.take_succ_cons,List.take_zero,run,RegExpSubclass.ForOf.next,pulled]
        dsimp only [bind,Option.bind]
        rw [bound]
        dsimp only [bind,Option.bind]
        rw [call,ite_eq_left good,fresh]
        dsimp only [bind,Option.bind]
        rw [ready]
        dsimp only [bind,Option.bind]
        rw [sent]
        dsimp only [bind,Option.bind]
        rw [observed]
        rfl
      next => cases rest

end JsProof.Test262.RegExpSubclassCallback.Phases
