import Test262SmStrictFrozenDelete

/-!
A complete strict-first comparison now carries the actual heap across both helper calls. Test the source's final counter with SameValue. The callback's inherited strictness and the helper's direct eval mode are independent.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.SmStrictFrozen
open Objects
open Values (Text)
open JsProof.Test262.Runtime (Tokens Lexeme)
open AsyncFromSync (take tight finish textToken)
open GeneratorMeta (ascii unpack guarded)

open GeneratorMeta (V key flag num str repack)
open AsyncFromSync (numberToken booleanToken)

open SmStrictBehavior (Row Request)
open Assign (lengthKey indexKey)

open SmStrictBehavior (Model Verified)
open Objects.Update (Operation)

open SmStrictWrites (Store calls arithmetic)
open Objects.Compound
open JsProof.Test262.Compound.ArithmeticNumber (sum)

open SmStrictSyntax (Ready)
open SmStrictBehavior (Delivered)

def model (outer : Bool) (p : Program) (h : Store) : Model Query Unit :=
  ⟨SmStrictSyntax.analyze shape,Query.strict,execute outer p.name h⟩

def trial (outer strict : Bool) (p : Program) (r : Request) (h : Store) : Option Store := do
  let q ← SmStrictSyntax.analyze shape r.code
  guard (decide (q.strict = strict))
  let (c,t) ← execute outer p.name h q
  guard (r.goal.test c)
  pure t

def Trial (outer strict : Bool) (p : Program) (r : Request) (h t : Store) :=
  ∃ q, SmStrictSyntax.Decoded shape r.code q ∧ q.strict = strict ∧ Deleted outer p.name q h t ∧
    r.goal.test (denied strict) = true ∧
    ∀ s, Ready s → Delivered (model outer p h) r (denied strict) t s

theorem tested {outer strict p r h t} (ok : trial outer strict p r h = some t) :
    Trial outer strict p r h t := by
  obtain ⟨q,read,ok⟩ := unpack ok
  obtain ⟨_,mode,ok⟩ := unpack ok
  obtain ⟨⟨c,u⟩,done,ok⟩ := unpack ok
  obtain ⟨_,goal,ok⟩ := unpack ok
  cases ok
  obtain ⟨eq,del⟩ := deletion done
  have yes : q.strict = strict := of_decide_eq_true (guarded mode)
  rw [yes] at eq
  cases eq
  exact ⟨q,SmStrictSyntax.decoded_iff.mp read,yes,del,guarded goal,
    fun _ ready => SmStrictBehavior.transfers ready read done (guarded goal)⟩

def check (outer : Bool) (p : Program) : Option Unit := do
  let mid ← trial outer true p p.pair.tight (initial p)
  let last ← trial outer false p p.pair.loose mid
  let x ← lookup last g (key "hits")
  guard (decide (x = num p.expected))

structure Sequence (outer : Bool) (p : Program) (mid last : Store) : Prop where
  strict : Trial outer true p p.pair.tight (initial p) mid
  loose : Trial outer false p p.pair.loose mid last
  count : ∃ x, Get calls last g (key "hits") (.object g) last.nodes.length (.normal x,last) ∧
    decide (x = num p.expected) = true

theorem sequence {outer p} (ok : check outer p = some ()) :
    ∃ mid last, Sequence outer p mid last := by
  obtain ⟨mid,a,ok⟩ := unpack ok
  obtain ⟨last,b,ok⟩ := unpack ok
  obtain ⟨x,read,ok⟩ := unpack ok
  exact ⟨mid,last,tested a,tested b,x,get_iff.mpr (fetched read),guarded ok⟩

theorem Sequence.observed {outer p mid last} (ok : Sequence outer p mid last) :
    let errors := SmStrictSyntax.initial
    (EvalResult.Performs (model outer p (initial p)).engine true ⟨false,true⟩
      (.primitive (.text p.pair.tight.code)) ⟨none,errors⟩
      (.thrown (.object errors.nodes.length)) ⟨some mid,SmStrictSyntax.next errors⟩ ∧
    EvalResult.Performs (model outer p mid).engine true ⟨false,true⟩
      (.primitive (.text p.pair.loose.code)) ⟨none,SmStrictSyntax.next errors⟩
      (.normal (flag false)) ⟨some last,SmStrictSyntax.next errors⟩) := by
  obtain ⟨_,_,_,_,_,a⟩ := ok.strict
  obtain ⟨_,_,_,_,_,b⟩ := ok.loose
  exact ⟨(a _ SmStrictSyntax.ready).1,(b _ SmStrictSyntax.ready.after).1⟩

def approved (p : Program) := (check false p).isSome && (check true p).isSome
def Runs (p : Program) := ∀ outer, check outer p = some () ∧ ∃ mid last, Sequence outer p mid last

theorem approved_iff {p} : approved p = true ↔ Runs p := by
  constructor
  · intro ok outer
    have yes : (check outer p).isSome = true := by
      cases outer
      · exact (Bool.and_eq_true_iff.mp ok).1
      · exact (Bool.and_eq_true_iff.mp ok).2
    cases hit : check outer p with
    | none => rw [hit] at yes;cases yes
    | some u => cases u;exact ⟨rfl,sequence hit⟩
  · intro ok
    rw [approved,(ok false).1,(ok true).1];rfl

def Pass (strict : Bool) (source : String) :=
  ∃ ts p, LexedWith lex strict source ts ∧ parse ts = some p ∧ Runs p

theorem verified {raw header body : String} {ts p}
    (bind : raw = header ++ body) (comment : headerOK header = true)
    (tokens : lex body = .ok ts) (parsed : parse ts = some p)
    (ok : approved p = true) (strict : Bool) :
    Pass strict (script strict raw) :=
  ⟨ts,p,lexedWith lex bind comment tokens strict,parsed,approved_iff.mp ok⟩

theorem Pass.replay (ok : Pass strict source) :
    ∃ ts p, LexedWith lex strict source ts ∧ parse ts = some p ∧ approved p = true := by
  obtain ⟨ts,p,spelling,read,checked⟩ := ok
  exact ⟨ts,p,spelling,read,approved_iff.mpr checked⟩

end JsProof.Test262.SmStrictFrozen
