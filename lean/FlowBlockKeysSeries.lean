import FlowBlockKeysReturn

/-!
The next round takes the heap left by the previous round. Its result
replaces the prior array identifier. Empty round lists preserve both.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.BlockKeysComposition
open Flow.Linear
open AnnexEvalComposition (Trace then_iff done_iff bind_iff unique)
open Values (Text)
open GeneratorMeta (V num)
open Objects (ObjectId Key)
open EditScripts (Realm)
open ForOf.Lexical (Memory Closure)
open BlockKeys (Entry Input text request method initial)
variable {h t u : Realm} {a i n : Nat} {key : Key} {v : V} {x : Input}
  {m cells : Memory} {ks more : List Text} {fs : List Entry} {input : Text}
  {p : BlockKeys.Program} {strict : Bool}

open BlockKeys (Claim Round)
variable {checks : List Claim} {rs qs : List Round} {previous last : Option ObjectId}

def verify (a : ObjectId) : List Claim → Code Realm Unit
  | [] => .done ()
  | c :: cs => (expect a c.query.key c.expected.value).bind fun _ => verify a cs

theorem verify_iff : Trace (verify a checks) h () t ↔ BlockKeys.Observed h a checks ∧ h = t := by
  induction checks with
  | nil =>
    constructor
    · exact fun w => ⟨.nil,(done_iff.mp w).2⟩
    · exact fun w => done_iff.mpr ⟨rfl,w.2⟩
  | cons c cs ih =>
    rw [verify,then_iff]
    constructor
    · rintro ⟨_,head,rest⟩
      obtain ⟨got,rfl⟩ := expect_iff.mp head
      obtain ⟨tail,rfl⟩ := ih.mp rest
      exact ⟨.cons got tail,rfl⟩
    · rintro ⟨obs,rfl⟩
      cases obs with
      | cons got tail => exact ⟨_,expect_iff.mpr ⟨got,rfl⟩,ih.mpr ⟨tail,rfl⟩⟩

def run (previous : Option ObjectId) : List Round → Code Realm (Option ObjectId)
  | [] => .done previous
  | r :: rs => (returned r.input).bind fun a =>
      (verify a r.checks).bind fun _ => run (some a) rs

theorem run_iff : Trace (run previous rs) h last u ↔ BlockKeys.Series h previous rs u last := by
  induction rs generalizing h previous with
  | nil =>
    constructor
    · intro ok;obtain ⟨rfl,rfl⟩ := done_iff.mp ok;exact .nil
    · intro ok;cases ok;exact done_iff.mpr ⟨rfl,rfl⟩
  | cons r rs ih =>
    rw [run,bind_iff]
    constructor
    · rintro ⟨a,t,hit,rest⟩
      obtain ⟨_,w⟩ := returned_iff.mp hit
      obtain ⟨_,check,path⟩ := then_iff.mp rest
      obtain ⟨observed,rfl⟩ := verify_iff.mp check
      exact .cons w observed (ih.mp path)
    · intro series
      cases series with
      | cons hit check tail =>
        exact ⟨_,_,returned_iff.mpr ⟨_,hit⟩,
          then_iff.mpr ⟨_,verify_iff.mpr ⟨check,rfl⟩,ih.mpr tail⟩⟩

theorem append : Trace (run previous (rs ++ qs)) h last u ↔
    ∃ id m, Trace (run previous rs) h id m ∧ Trace (run id qs) m last u := by
  induction rs generalizing h previous with
  | nil =>
    rw [List.nil_append]
    constructor
    · exact fun path => ⟨previous,h,done_iff.mpr ⟨rfl,rfl⟩,path⟩
    · rintro ⟨_,_,first,path⟩
      obtain ⟨rfl,rfl⟩ := done_iff.mp first
      exact path
  | cons r rs ih =>
    rw [List.cons_append,run,bind_iff]
    constructor
    · rintro ⟨a,t,called,rest⟩
      obtain ⟨s,checked,tail⟩ := then_iff.mp rest
      obtain ⟨id,m,left,right⟩ := ih.mp tail
      exact ⟨id,m,bind_iff.mpr ⟨a,t,called,then_iff.mpr ⟨s,checked,left⟩⟩,right⟩
    · rintro ⟨id,m,left,right⟩
      rw [run,bind_iff] at left
      obtain ⟨a,t,called,rest⟩ := left
      obtain ⟨s,checked,tail⟩ := then_iff.mp rest
      exact ⟨a,t,called,then_iff.mpr ⟨s,checked,ih.mpr ⟨id,m,tail,right⟩⟩⟩

end JsProof.Test262.BlockKeysComposition
