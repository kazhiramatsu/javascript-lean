import Test262HarnessCatchOrigin

/-!
A helper-specific gate, caller variables, nested catch binding and observed constructor identity.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.HarnessCatch
open Objects
open Values (Number Text Datum)
open GeneratorMeta (V key num str flag ascii)
open TryCatch (World Action fetch write property)
open JsProof.Test262.Runtime (Lexeme Tokens)
open AsyncFromSync (take tight textToken numberToken)

open HarnessSelf (equal same_iff)
open ResourceStack (gate)

def prepare (strict : Bool) : Call → Option (Action × World)
  | .order before inside => do
    let (.normal (some v),h) ← check strict before AsyncSelf.initial | none
    let (.normal _,t) ← HarnessSelf.compare .truth v .undef h | none
    pure (check strict inside,t)
  | .detach none => do
    let (_,t) ← buffer strict AsyncSelf.initial
    pure (absent strict,t)
  | .detach (some msg) => do
    let (m,t) ← stub strict msg
    pure (realHost strict m,t)
  | .typed => some (typed strict [],AsyncSelf.initial)

theorem order_ready {strict before inside k t}
    (ok : prepare strict (.order before inside) = some (k,t)) :
    ∃ h v, check strict before AsyncSelf.initial = some (.normal (some v),h) ∧
      (∃ z, HarnessSelf.compare .truth v .undef h = some (.normal z,t)) ∧ k = check strict inside := by
  obtain ⟨⟨r,h⟩,read,rest⟩ := Assign.bind_some_iff.mp ok
  cases r <;> try cases rest;done
  rename_i value
  cases value <;> try cases rest;done
  obtain ⟨⟨r,w⟩,verified,eq⟩ := Assign.bind_some_iff.mp rest
  cases r <;> cases eq
  exact ⟨h,_,read,⟨_,verified⟩,rfl⟩

def content (h : World) (e : V) : Option Text → Option Unit
  | none => some ()
  | some msg => guard (property h e "message" = some (.primitive (.text msg)))

def inspect (strict : Bool) (p : Program) : Action := fun h => do
  let t ← write strict "threw" (flag true) h
  let e ← fetch strict "err" t
  let ctor ← property t e "constructor"
  let expected ← fetch strict p.name t
  guard (equal ctor expected)
  content t e p.message
  HarnessSelf.normal t

theorem inspected {strict p h t} (ok : inspect strict p h = some (.normal (some .undef),t)) :
    write strict "threw" (flag true) h = some t ∧
    ∃ e ctor, fetch strict "err" t = some e ∧
    property t e "constructor" = some ctor ∧ fetch strict p.name t = some ctor ∧
    content t e p.message = some () := by
  obtain ⟨w,update,rest⟩ := Assign.bind_some_iff.mp ok
  obtain ⟨e,caught,rest⟩ := Assign.bind_some_iff.mp rest
  obtain ⟨ctor,actual,rest⟩ := Assign.bind_some_iff.mp rest
  obtain ⟨expected,want,rest⟩ := Assign.bind_some_iff.mp rest
  obtain ⟨_,exactCtor,rest⟩ := Assign.bind_some_iff.mp rest
  have eq := (same_iff ctor expected).mp (gate.mp exactCtor)
  obtain ⟨⟨⟩,text,done⟩ := Assign.bind_some_iff.mp rest
  cases done
  subst expected
  exact ⟨update,_,_,caught,actual,want,text⟩

def handler (strict : Bool) (p : Program) := TryCatch.catchAs "err" (inspect strict p)

/-- The final unentered if returns undefined, with threw still true. -/
def run (strict : Bool) (p : Program) : Option World := do
  let (k,h) ← prepare strict p.body
  let t ← HarnessSelf.declare strict "threw" (flag false) h
  guard (fetch strict "threw" t = some (flag false))
  let (.thrown e,u) ← k t | none
  let (.normal (some .undef),w) ← handler strict p e u | none
  guard (fetch strict "threw" w = some (flag true))
  pure w

def Execution (strict : Bool) (w : World) (p : Program) :=
  ∃ k h t e u, prepare strict p.body = some (k,h) ∧
  HarnessSelf.declare strict "threw" (flag false) h = some t ∧
  fetch strict "threw" t = some (flag false) ∧
  k t = some (.thrown e,u) ∧ handler strict p e u = some (.normal (some .undef),w) ∧
  TryFlow.Execution .undef k (some (handler strict p)) none t (.normal (some .undef),w) ∧
  fetch strict "threw" w = some (flag true)

theorem executed {strict p w} (ok : run strict p = some w) : Execution strict w p := by
  obtain ⟨⟨k,h⟩,init,rest⟩ := Assign.bind_some_iff.mp ok
  obtain ⟨t,bound,rest⟩ := Assign.bind_some_iff.mp rest
  obtain ⟨_,no,rest⟩ := Assign.bind_some_iff.mp rest
  obtain ⟨⟨r,u⟩,body,rest⟩ := Assign.bind_some_iff.mp rest
  cases r <;> try cases rest;done
  obtain ⟨⟨r,s⟩,handled,rest⟩ := Assign.bind_some_iff.mp rest
  cases r <;> try cases rest;done
  rename_i v
  cases v <;> try cases rest;done
  rename_i v
  cases v <;> try cases rest;done
  rename_i d
  cases d <;> try cases rest;done
  obtain ⟨_,yes,eq⟩ := Assign.bind_some_iff.mp rest
  cases eq
  exact ⟨k,h,t,_,u,init,bound,gate.mp no,body,handled,TryFlow.caught body handled,gate.mp yes⟩

def Runs (helper : Helper) (p : Program) := p.body.helper = helper ∧
  ∀ strict, ∃ t, run strict p = some t ∧ Execution strict t p

def approved (helper : Helper) (p : Program) :=
  decide (p.body.helper = helper) && ((run false p).isSome && (run true p).isSome)

theorem complete {p strict} : (run strict p).isSome = true ↔
    ∃ t, run strict p = some t ∧ Execution strict t p := by
  constructor
  · intro ok
    cases eq : run strict p with
    | none => rw [eq] at ok;cases ok
    | some t => exact ⟨t,rfl,executed eq⟩
  · rintro ⟨t,eq,_⟩;rw [eq];rfl

theorem approved_iff {helper p} : approved helper p = true ↔ Runs helper p := by
  rw [approved,Bool.and_eq_true,Bool.and_eq_true,decide_eq_true_eq,Runs]
  exact ⟨fun ⟨eq,f,t⟩ => ⟨eq,fun s => by cases s;exact complete.mp f;exact complete.mp t⟩,
    fun ⟨eq,ok⟩ => ⟨eq,complete.mpr (ok false),complete.mpr (ok true)⟩⟩

end JsProof.Test262.HarnessCatch
