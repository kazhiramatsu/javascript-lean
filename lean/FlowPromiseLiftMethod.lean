import FlowPromiseLiftInvoke

/-! A direct call of the intrinsic species getter uses its own descriptor and
the supplied receiver. Restoration is unconditional on normal and abrupt
completions and only writes configurable intrinsic slots. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.Test262.PromiseLiftComposition
open PromiseLift
open Objects (ObjectId)
open Flow.Linear (Code effect store machine expansion fetch insist)


def getterCall (v : Val) : Call :=
  .read fun h => fetch (h.node native) fun p =>
    match p.own speciesKey with
    | some (.accessor (some fn) ..) => fire fn v []
    | _ => .blocked "missing species getter"

theorem getterCall_eq (v : Val) (h : Heap) : effect (getterCall v) h = callGetter h v := by
  rw [getterCall,effect,Flow.Linear.lookup,callGetter]
  cases h.node native with
  | none => rfl
  | some p =>
    dsimp only [Option.bind_eq_bind,Option.bind]
    cases p.own speciesKey with
    | none => rfl
    | some d =>
      cases d with
      | data => rfl
      | accessor fn =>
        cases fn with
        | none => rfl
        | some fn =>
          dsimp only [fire,calls]
          cases (fn == getter) <;> cases (fn == poison) <;> rfl

def missing : Call :=
  (access native thenKey (.object native)).bind fun
    | .normal (.primitive .undef) => .done .typeError
    | _ => .blocked "unexpected static then"

theorem missing_eq (h : Heap) : effect missing h = absent h := by
  rw [missing,Flow.Linear.sequence,access_eq,absent]
  cases read h native thenKey (.object native) with
  | none => rfl
  | some pair =>
    obtain ⟨r,t⟩ := pair
    cases r with
    | normal v =>
      cases v with
      | primitive p => cases p <;> rfl
      | _ => rfl
    | _ => rfl

def method (p : Trial) : Call :=
  match p.method with
  | .chain => thenCall p.base (first p.args) (second p.args)
  | .recover => send p.base undef (first p.args)
  | .cleanup => onFinally p.base p.args
  | .absentStatic => missing
  | .speciesGetter => getterCall p.base.value

theorem method_eq (p : Trial) (h : Heap) : effect (method p) h = p.raw h := by
  unfold method Trial.raw
  cases p.method with
  | chain => exact then_eq ..
  | recover => exact send_eq ..
  | cleanup => exact finally_eq ..
  | absentStatic => exact missing_eq h
  | speciesGetter => exact getterCall_eq ..

def restoreSlot (id : ObjectId) (k : Objects.Key) (d : Objects.Descriptor) : Code Heap Unit :=
  .read fun h => fetch (h.node id) fun p => fetch (p.own k) fun old =>
    insist old.configurable <| .write (h.setNode id (p.put k d))
      (.read fun u => .write (log u (.restore id k)) (.done ()))

theorem restore_eq (id : ObjectId) (k : Objects.Key) (d : Objects.Descriptor) (h : Heap) :
    store (restoreSlot id k d) h = restore h id k d := by
  rw [restoreSlot,Flow.Linear.store_read,Flow.Linear.store_fetch,restore]
  cases h.node id with
  | none => rfl
  | some p =>
    dsimp only [Option.bind_eq_bind,Option.bind]
    rw [Flow.Linear.store_fetch]
    cases p.own k with
    | none => rfl
    | some d => dsimp only [Option.bind_eq_bind,Option.bind]; cases d.configurable <;> rfl

def reset (p : Trial) : Code Heap Unit :=
  if p.ctor == .replace then restoreSlot native speciesKey speciesDesc
  else if p.base == .proxy then restoreSlot proto thenKey (methodDesc builtin)
  else .done ()

theorem reset_eq (p : Trial) (h : Heap) : store (reset p) h = p.finish h := by
  unfold reset Trial.finish
  cases (p.ctor == .replace) <;> cases (p.base == .proxy) <;> first | rfl | exact restore_eq ..

def trial (p : Trial) : Call := (method p).bind fun reply => (reset p).bind fun _ => .done reply

theorem trial_eq (p : Trial) : effect (trial p) p.initial = p.run := by
  rw [trial,Flow.Linear.sequence,method_eq,Trial.run]
  cases p.raw p.initial with
  | none => rfl
  | some pair =>
    obtain ⟨r,t⟩ := pair
    dsimp only [Option.bind_eq_bind,Option.bind]
    rw [Flow.Linear.resume,reset_eq]; rfl

end JsProof.Test262.PromiseLiftComposition
