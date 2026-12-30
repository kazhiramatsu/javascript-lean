import Test262SmStrictPutCases

/-!
Success requires the complete admitted body and one completed assert.throws handler for every TypeError demand. The mixed primitive assignment loop is limited to a non-strict outer Script.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.SmStrictPut
open Objects
open Values (Text)
open JsProof.Test262.Runtime (Tokens Lexeme)
open AsyncFromSync (take tight finish textToken)
open GeneratorMeta (ascii unpack guarded)

open GeneratorMeta (V key flag num str repack)
open AsyncFromSync (numberToken booleanToken)


open SmStrictReceiver (Store calls initial proto)
open Objects.Iteration

def callAll (a b : Values.Datum) : Option Store := do
  let u ← nullCall a initial
  let v ← nullCall b u
  create v

def accepted (outer : Bool) : Program → Option Store
  | .iteration items b => do
    guard (!outer)
    let t ← drain items (body b)
    pure t.heap
  | .invoke a b => callAll a b

def Program.errors : Program → Nat
  | .iteration xs _ => 2 * xs.values.length
  | .invoke .. => 2

def approved (outer : Bool) (p : Program) :=
  (accepted outer p).isSome && (checkedErrors p.errors HarnessSelf.initial).isSome

inductive Effects (outer : Bool) : Program → Store → Prop
  | loop : outer = false → Walk items (body b) t → t.cursor.source = none →
      (∀ x ∈ items.values, ∃ j u h, ArrayBody.active u j x ∧ Completed b x u.heap h) →
      Effects outer (.iteration items b) t.heap
  | invoke : nullCall a initial = some u → nullCall b u = some v → create v = some t →
      Effects outer (.invoke a b) t

theorem effects {outer p t} (ok : accepted outer p = some t) : Effects outer p t := by
  cases p with
  | iteration =>
    obtain ⟨_,loose,ok⟩ := unpack ok
    obtain ⟨_,done,ok⟩ := unpack ok
    cases ok
    obtain ⟨walk,last⟩ := consumed done
    exact .loop ((Bool.not_eq_true' _).mp (guarded loose)) walk last (fun _ seen => every walk seen)
  | invoke =>
    obtain ⟨_,a,ok⟩ := unpack ok
    obtain ⟨_,b,c⟩ := unpack ok
    exact .invoke a b c

def Runs (outer : Bool) (p : Program) :=
  ∃ t s, accepted outer p = some t ∧ Effects outer p t ∧
    checkedErrors p.errors HarnessSelf.initial = some s ∧ Errors p.errors HarnessSelf.initial s

theorem approved_iff {outer p} : approved outer p = true ↔ Runs outer p := by
  rw [approved,Bool.and_eq_true_iff]
  constructor
  · rintro ⟨body,handlers⟩
    cases d : accepted outer p with
    | none => rw [d] at body;cases body
    | some t =>
      cases c : checkedErrors p.errors HarnessSelf.initial with
      | none => rw [c] at handlers;cases handlers
      | some s => exact ⟨t,s,d,effects d,c,errors c⟩
  · rintro ⟨t,s,d,_,c,_⟩
    rw [d,c]
    exact ⟨rfl,rfl⟩

def Pass (strict : Bool) (source : String) :=
  ∃ ts p, LexedWith lex strict source ts ∧ parse ts = some p ∧ Runs strict p

theorem verified {strict} {raw header body : String} {ts p}
    (bind : raw = header ++ body) (comment : headerOK header = true)
    (tokens : lex body = .ok ts) (parsed : parse ts = some p)
    (ok : approved strict p = true) :
    Pass strict (script strict raw) :=
  ⟨ts,p,lexedWith lex bind comment tokens strict,parsed,approved_iff.mp ok⟩

theorem both {raw header body : String} {ts p}
    (bind : raw = header ++ body) (comment : headerOK header = true)
    (tokens : lex body = .ok ts) (parsed : parse ts = some p)
    (loose : approved false p = true) (tight : approved true p = true) :
    ∀ m, Pass m (script m raw) := by
  intro m
  cases m
  · exact verified bind comment tokens parsed loose
  · exact verified bind comment tokens parsed tight

theorem Pass.replay {strict source} (ok : Pass strict source) :
    ∃ ts p, LexedWith lex strict source ts ∧ parse ts = some p ∧ approved strict p = true := by
  obtain ⟨ts,p,spelling,read,checked⟩ := ok
  exact ⟨ts,p,spelling,read,approved_iff.mpr checked⟩

end JsProof.Test262.SmStrictPut
