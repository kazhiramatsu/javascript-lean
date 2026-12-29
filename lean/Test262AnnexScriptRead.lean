import Test262AnnexScriptRun

/-!
Global declarations and checks consume a complete Script. A wrapper first declares a global slot, then executes a parameterless anonymous function that saves f once. Only comparisons on the saved slot may follow it. Both forms use the existing non-eval command decoder on the original tokens.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.AnnexScript
open GeneratorMeta (key ascii num str unpack repack)
open AnnexEval (V State Home Name Form Literal Block Slot Command Code Outcome Probe Source
  enter allocate get invoke Step Trace Instantiated Installed claims)
open ScopeEval (allowed)
open AnnexProperty (permit)

open JsProof.Test262.Runtime (Tokens)
open AsyncFromSync (take)

abbrev lex := AsyncFromSync.lexAll

def matchesSlot (x y : Slot) := x.spelling == y.spelling

def inside (slot : Option Slot) : Command → Bool
  | .save x => match slot with
    | none => false
    | some y => matchesSlot x y
  | .assertion q => slot.isNone && match q.source with
    | .f => true
    | _ => false
  | _ => true

def captures : Code → Nat
  | [] => 0
  | .save _ :: rest => captures rest + 1
  | _ :: rest => captures rest

def outside (slot : Slot) (q : Probe) :=
  match q.source with
  | .f => false
  | .snapshot x => matchesSlot slot x

def nested : Nat → Tokens → Option (Code × Tokens)
  | 0,_ => none
  | fuel+1,ts =>
    match ts with
    | ⟨.rc,_⟩::rest => some ([],rest)
    | _ => do
      let (c,t) ← AnnexEval.command ts
      let (body,t) ← nested fuel t
      pure (c::body,t)

def assertions : Nat → Tokens → Option (List Probe)
  | _,[] => some []
  | 0,_ => none
  | fuel+1,ts => do
    let (q,t) ← AnnexEval.assertion ts
    pure (q::(← assertions fuel t))

def wrapper (ts : Tokens) : Option Program := do
  let (slot,t) ← AnnexEval.slot ts
  let t ← take [.semi,.lp,.word "function",.lp,.rp,.lc] t
  let (body,t) ← nested t.length t
  let t ← take [.lp,.rp,.rp,.semi] t
  let qs ← assertions t.length t
  guard (body.all (inside (some slot)))
  guard (captures body == 1)
  guard (qs.all (outside slot))
  pure ⟨some slot,body,qs⟩

def global (ts : Tokens) : Option Program := do
  let cs ← AnnexEval.decode ts
  guard (cs.all (inside none))
  pure ⟨none,cs,[]⟩

def parse (ts : Tokens) : Option Program :=
  match ts with
  | ⟨.word "var",_⟩::⟨.word "f",_⟩::_ => global ts
  | ⟨.word "var",_⟩::tail => wrapper tail
  | _ => global ts

inductive Inside : Tokens → Code → Tokens → Prop
  | endBody : Inside (⟨.rc,b⟩::ts) [] ts
  | cons : AnnexEval.command ts = some (c,t) → Inside t cs rest → Inside ts (c::cs) rest

theorem nested_complete {n ts code rest} (ok : nested n ts = some (code,rest)) :
    Inside ts code rest := by
  induction n generalizing ts code with
  | zero => cases ok
  | succ n ih =>
    unfold nested at ok
    split at ok
    next => cases ok;exact .endBody
    next =>
      obtain ⟨⟨c,t⟩,first,ok⟩ := unpack ok
      obtain ⟨⟨cs,last⟩,next,eq⟩ := unpack ok
      cases eq
      exact .cons first (ih next)

inductive Outside : Tokens → List Probe → Prop
  | nil : Outside [] []
  | cons : AnnexEval.assertion ts = some (q,t) → Outside t qs → Outside ts (q::qs)

theorem assertions_complete {n ts qs} (ok : assertions n ts = some qs) :
    Outside ts qs := by
  induction n generalizing ts qs with
  | zero => cases ts <;> cases ok; exact .nil
  | succ n ih =>
    cases ts with
    | nil => cases ok; exact .nil
    | cons a ts =>
      rw [assertions] at ok <;> try exact (fun h => nomatch h)
      obtain ⟨⟨q,t⟩,first,ok⟩ := unpack ok
      obtain ⟨qs,next,eq⟩ := unpack ok
      cases eq
      exact .cons first (ih next)

theorem wrapper_complete {ts p} (ok : wrapper ts = some p) :
    ∃ slot a b c d, AnnexEval.slot ts = some (slot,a) ∧ p.slot = some slot ∧
    take [.semi,.lp,.word "function",.lp,.rp,.lc] a = some b ∧
    Inside b p.body c ∧ take [.lp,.rp,.rp,.semi] c = some d ∧ Outside d p.after ∧
    p.body.all (inside p.slot) = true ∧ captures p.body = 1 ∧
    p.after.all (outside slot) = true := by
  obtain ⟨⟨slot,a⟩,start,ok⟩ := unpack ok
  obtain ⟨b,head,ok⟩ := unpack ok
  obtain ⟨⟨code,c⟩,nestedCode,ok⟩ := unpack ok
  obtain ⟨d,tail,ok⟩ := unpack ok
  obtain ⟨qs,checked,ok⟩ := unpack ok
  obtain ⟨_,valid,ok⟩ := unpack ok
  obtain ⟨_,one,ok⟩ := unpack ok
  obtain ⟨_,probes,eq⟩ := unpack ok
  cases eq
  exact ⟨_,_,_,_,_,start,rfl,head,nested_complete nestedCode,tail,
    assertions_complete checked,allowed valid,Nat.eq_of_beq_eq_true (allowed one),allowed probes⟩

theorem global_complete {ts p} (ok : global ts = some p) :
    p.slot = none ∧ AnnexEval.Complete ts p.body ∧ p.body.all (inside none) = true ∧ p.after = [] := by
  obtain ⟨_,all,ok⟩ := unpack ok
  obtain ⟨_,valid,eq⟩ := unpack ok
  cases eq
  exact ⟨rfl,AnnexEval.complete all,allowed valid,rfl⟩

end JsProof.Test262.AnnexScript
