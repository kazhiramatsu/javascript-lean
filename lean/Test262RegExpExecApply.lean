import Test262RegExpExecRealm

/-! Install an explicit callable body without admitting arbitrary
unmodeled execution. Its only invocation path under RegExpExec passes
the captured matcher and a single subject. The same conversion rules
continue to apply to user-defined toString and valueOf methods. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.RegExpActions
open Objects
open Values (Text)
open StringScripts (State World)
open RegExpWord (generatorId)

abbrev Callback (A : Type) :=
  A → World → ObjectId → Text → Option (Outcome State Objects.Value)

variable {A : Type}

def callable (method : Option (ObjectId × A)) (h : World) (fn : Objects.Value) :=
  (method.any fun p => decide (fn = .object p.1)) || StringScripts.callable h fn

def call (method : Option (ObjectId × A)) (eval : Callback A) (h : World)
    (fn receiver : Objects.Value) (args : List Objects.Value) :
    Option (Outcome State Objects.Value) :=
  match method with
  | none => StringCalls.call h fn receiver args
  | some (id,body) =>
    if fn = .object id then
      match receiver,args with
      | .object i,[.primitive (.text s)] => eval body h i s
      | _,_ => none
    else StringCalls.call h fn receiver args

theorem call_exact (eval : Callback A) (body : A) (h : World) (i j : ObjectId) (s : Text) :
    callable (some (i,body)) h (.object i) = true ∧
    call (some (i,body)) eval h (.object i) (.object j) [.primitive (.text s)] =
      eval body h j s := by
  constructor
  · change (decide (Objects.Value.object i = .object i) || _) = true
    rw [decide_eq_true rfl];rfl
  · rw [call]
    rw [ite_eq_left rfl]

def operations (handler : Handler A) (eval : Callback A) : RegExpExec.Ops State where
  strings := {StringCalls.ops with conversion := {
    get := StringScripts.lookup
    callable := callable handler.method
    call := call handler.method eval }}
  getter := StringFlags.getter handler.realm.scope
  setter := StringScripts.getter
  fuel := 3
  branded := fun _ i => (StringFlags.original handler.realm.scope i).isSome
  builtin := fun _ _ _ => none

def advanceSite : StringMethodLoan.Site := ⟨IteratorObjects.nextKey,RegExpIterator.nextId⟩

def resume (x : Input) (handler : Handler A) (eval : Callback A)
    (phase : RegExpExec.Phase) := do
  let h ← StringTrim.locate advanceSite handler.realm.heap (.object generatorId)
  RegExpExec.request (operations handler eval) x.request h phase

def Resumed (x : Input) (handler : Handler A) (eval : Callback A) (phase : RegExpExec.Phase)
    (out : Outcome State (Option ObjectId)) :=
  ∃ h, StringMethodLoan.Resolved advanceSite handler.realm.heap (.object generatorId) h ∧
    IteratorObjects.accepts generatorId (.object generatorId) = true ∧
    RegExpExec.Requested (operations handler eval) x.request h phase out

theorem resumed {eval : Callback A} (ok : resume x handler eval phase = some out) :
    Resumed x handler eval phase out := by
  obtain ⟨h,lookup,ran⟩ := Assign.bind_some_iff.mp ok
  exact ⟨h,StringTrim.located lookup,IteratorObjects.accepts_iff.mpr rfl,
    RegExpExec.request_iff.mp ran⟩

theorem dynamic {eval : Callback A} {handler : Handler A}
    (bound : handler.method = some (i,body))
    (found : RegExpExec.Read (operations handler eval) h r RegExpExec.execKey
      (.normal (.object i),t))
    (thrown : eval body t r s = some (.throwValue e,u)) :
    RegExpExec.Executes (operations handler eval) h r s (.throwValue e,u) := by
  obtain ⟨yes,called⟩ := call_exact eval body t i r s
  refine .normal found (.user ?_ (.thrown ?_))
  · change callable handler.method t (.object i) = true
    rw [bound];exact yes
  · change call handler.method eval t (.object i) (.object r) [.primitive (.text s)] = _
    rw [bound,called];exact thrown

end JsProof.Test262.RegExpActions
