import Test262AsyncYieldMethodObject

/-!
Abrupt continuations of a delegated async iteration. A null throw method takes the AsyncIteratorClose path with normal pending completion. An absent or null return method propagates the supplied argument through another Await.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.AsyncYieldMethod
open GeneratorMeta (V num)
open Objects (Completion)

/-- The continuation distinguishes an awaited result record from its
payload, and a failed protocol check from an unsupported method shape. -/
inductive Transfer where
  | record (id : Nat)
  | recovered (reason : V)
  | absent (value : V)
  | yielded (value : V)
  | reject (reason : V)
  deriving DecidableEq

abbrev Transition := Option (Transfer × Store)

def start (s : Store) : Transition := do
  let (id,h) ← initial s
  return (.record id,h)

def close (s : Store) : Transition := do
  let (none,h) ← getMethod (emit s .close) (GeneratorMeta.key "return") | none
  return (.reject protocolError,h)

def issue (s : Store) (op : Method) (arg : V) : Transition := do
  match op with
  | .next => none
  | .leave | .raise =>
    let key := if op = .leave then "return" else "throw"
    let (m,h) ← getMethod s (GeneratorMeta.key key)
    match m with
    | some fn =>
      let (id,h) ← invoke h fn arg
      pure (.record id,h)
    | none => if op = .leave then pure (.absent arg,h) else close h

/-- The nested catch variable and the function's thrown binding hold
the same object. There is no expression between assignment and return
that can change either reference. Explicit return will await it. -/
def afterRecord (form : Form) (s : Store) (id : Nat) : Transition := do
  let (result,h) ← inspect s id
  match form,result with
  | _,.normal v => pure (.yielded v,h)
  | .caught _,.throwValue e =>
    let thrown := e
    pure (.recovered thrown,emit h (.caught e))
  | _,_ => none

def firstEvents : List Event := [.iterator,.invoke .next .undef,.readDone 1,.readValue 1]

theorem abrupt_caught (op : Method) (prior : List Event) :
    afterRecord (.caught op) (realm (.caught op) prior) 2 =
      some (.recovered token,realm (.caught op) (prior ++
        [.readDone 2,.readValue 2,.thrown token,.caught token])) := by
  rw [afterRecord,throwing_read]
  have eq : emit (realm (.caught op) (prior ++ [.readDone 2,.readValue 2,.thrown token]))
      (.caught token) = realm (.caught op) (prior ++
        [.readDone 2,.readValue 2,.thrown token,.caught token]) := by
    unfold emit realm
    dsimp only
    rw [List.append_assoc]
    rfl
  rw [← eq]
  rfl

theorem first_caught (prior : List Event) :
    afterRecord (.caught .next) (realm (.caught .next) prior) 1 =
      some (.recovered token,realm (.caught .next) (prior ++
        [.readDone 1,.readValue 1,.thrown token,.caught token])) := by
  have h : afterRecord (.caught .next) (realm (.caught .next) prior) 1 =
      some (.recovered token,realm (.caught .next) ((((prior ++ [.readDone 1]) ++
        [.readValue 1]) ++ [.thrown token]) ++ [.caught token])) := rfl
  rw [h,List.append_assoc,List.append_assoc,List.append_assoc]
  rfl

theorem null_return (prior : List Event) (v : V) :
    issue (realm .nullReturn prior) .leave v =
      some (.absent v,realm .nullReturn (prior ++ [.getReturn])) :=
  rfl

theorem absent_return (prior : List Event) (v : V) :
    issue (realm .missingReturn prior) .leave v = some (.absent v,realm .missingReturn prior) :=
  rfl

theorem null_throw (prior : List Event) (v : V) :
    issue (realm .nullThrow prior) .raise v =
      some (.reject protocolError,realm .nullThrow (prior ++ [.getThrow,.close,.getReturn])) := by
  have h : issue (realm .nullThrow prior) .raise v =
      some (.reject protocolError,realm .nullThrow (((prior ++ [.getThrow]) ++ [.close]) ++
        [.getReturn])) := rfl
  rw [h,List.append_assoc,List.append_assoc]
  rfl

theorem fresh_method (prior : List Event) (v : V) :
    issue (realm (.caught .leave) prior) .leave v =
      some (.record 2,realm (.caught .leave) (prior ++ [.invoke .leave v])) ∧
    issue (realm (.caught .raise) prior) .raise v =
      some (.record 2,realm (.caught .raise) (prior ++ [.invoke .raise v])) := ⟨rfl,rfl⟩

theorem promise_payload (prior : List Event) :
    afterRecord .rawPromise (realm .rawPromise prior) 1 =
      some (.yielded innerPromise,realm .rawPromise ((prior ++ [.readDone 1]) ++ [.readValue 1])) :=
  rfl

end JsProof.Test262.AsyncYieldMethod
