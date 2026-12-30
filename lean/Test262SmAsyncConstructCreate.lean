import Test262SmAsyncConstructRead

/-!
Calls and construction select the same AsyncFunction target. The lexical fragment only admits identifier parameter arguments and a single await expression. Complete arguments and their ToString conversions before reading the target prototype and allocating the new function.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.SmAsyncConstruct
open Objects
open Values (Number Text Datum)
open GeneratorMeta (V key num str flag ascii)
open TryCatch (World Action fetch write property)
open JsProof.Test262.Runtime (Lexeme Tokens)
open AsyncFromSync (take tight textToken numberToken)

open JsProof.Objects.DynamicFunction (Source Prepared prepare_iff Ordered visit_iff separate)
open SmCompile (argument convert bodyValue)
open GeneratorArity (Expected)

def Build.chunks (b : Build) := b.parameters.map ascii
def Build.parts (b : Build) := b.chunks ++ [body]
def Build.args (b : Build) := b.parts.map bodyValue
def Build.source (b : Build) : Source := ⟨List.intercalate [44] b.chunks,body⟩
def Build.signature (b : Build) : GeneratorArity.Formals :=
  ⟨b.parameters.map (fun name => ⟨name,none⟩),none⟩

theorem evalAll (h : World) (xs : List V) : Ordered argument h xs (.ok xs,h) := by
  induction xs with
  | nil => exact .done
  | cons x xs ih => exact .next (v:=x) (out:=(.ok xs,h)) rfl ih

theorem convertAll (h : World) (xs : List Text) :
    Ordered convert h (xs.map bodyValue) (.ok xs,h) := by
  induction xs with
  | nil => exact .done
  | cons x xs ih => exact .next (v:=x) (out:=(.ok xs,h)) rfl ih

theorem Build.prepared (b : Build) (h : World) :
    Prepared argument convert h b.args (.ok b.source,h) := by
  have step := Prepared.normal (evalAll h b.args) (convertAll h b.parts)
  rw [show separate b.parts = b.source from JsProof.Objects.DynamicFunction.final_body b.chunks body] at step
  exact step

theorem expected (ps : List String) :
    Expected ⟨ps.map (fun name => ⟨name,none⟩),none⟩ ps.length := by
  induction ps with
  | nil => exact .empty
  | cons x xs ih => exact .plain ih

theorem count_iff {b : Build} : Expected b.signature b.expected ↔ b.parameters.length = b.expected := by
  constructor
  · intro valid
    exact (expected b.parameters).unique.symm.trans valid.unique
  · intro eq
    rw [←eq]
    exact expected _

def Build.approved (b : Build) := b.legal && decide (b.parameters.length = b.expected)

structure Created (b : Build) (h t : World) : Prop where
  prepared : Prepared argument convert h b.args (.ok b.source,h)
  legal : b.legal = true
  awaitBody : SmAwaitParams.Legal false false (.body .asynchronous (.leaf .awaitOne))
  counted : Expected b.signature b.expected
  actual : target b.via = ctor
  prototype : Get TryCatch.calls h (target b.via) (key "prototype") (.object (target b.via))
    1 (.normal (.object proto),h)
  fresh : Record h t "anonymous" b.expected h.nodes.length

theorem created_iff {b : Build} (ready : Ready h) :
    b.approved = true ↔ ∃ t, Created b h t := by
  rw [Build.approved,Bool.and_eq_true,decide_eq_true_eq,←count_iff]
  constructor
  · rintro ⟨legal,counted⟩
    exact ⟨_,b.prepared h,legal,.block .operand,counted,effective _,
      by rw [effective]; exact ready.graph.2.2.2.2.2.2.1, ready.allocate _ _⟩
  · rintro ⟨_,ok⟩;exact ⟨ok.legal,ok.counted⟩

inductive Executed : List Build → World → World → Prop
  | done : Executed [] h h
  | next (step : Created b h m) (tail : Executed bs m t) : Executed (b::bs) h t

theorem executes_iff (ready : Ready h) (bs : List Build) :
    bs.all Build.approved = true ↔ ∃ t, Executed bs h t := by
  induction bs generalizing h with
  | nil => exact ⟨fun _ => ⟨h,.done⟩,fun _ => rfl⟩
  | cons b bs ih =>
    rw [List.all_cons,Bool.and_eq_true,created_iff ready]
    constructor
    · rintro ⟨⟨m,step⟩,ok⟩
      obtain ⟨t,tail⟩ := (ih (step.fresh.frame.2.1 ready)).mp ok
      exact ⟨t,.next step tail⟩
    · rintro ⟨t,run⟩
      cases run with
      | next head rest => exact ⟨⟨_,head⟩,(ih (head.fresh.frame.2.1 ready)).mpr ⟨_,rest⟩⟩

theorem Executed.size (run : Executed bs h t) :
    t.nodes.length = h.nodes.length + bs.length := by
  induction run with
  | done => rfl
  | next step _ ih => rw [ih,step.fresh.frame.1,List.length_cons,Nat.add_assoc,Nat.add_comm 1]

theorem Executed.frame (run : Executed bs h t) (seen : h.node i = some f) :
    t.node i = some f := by
  induction run with
  | done => exact seen
  | next created _ ih => exact ih (created.fresh.frame.2.2 i f seen)

theorem Executed.retained (run : Executed bs h t) (hit : b ∈ bs) :
    ∃ i, t.node i = some (closure "anonymous" b.expected) ∧
      ∃ prior after, Created b prior after ∧ i = prior.nodes.length := by
  induction run with
  | done => cases hit
  | next step tail ih =>
    cases hit with
    | head => exact ⟨_,tail.frame step.fresh.2.2.1,_,_,step,rfl⟩
    | tail _ more => exact ih more

end JsProof.Test262.SmAsyncConstruct
