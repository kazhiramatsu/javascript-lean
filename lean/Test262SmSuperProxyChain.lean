import Test262SmSuperProxyChainReturn

/-!
Check the trap argument and result before admitting the projected successful paths. Verify both complete foreign methods, the final call, and the independent numeric expectation.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.SmSuperProxyChain
open Objects
open Values (Text)
open JsProof.Test262.Runtime (Tokens Lexeme)
open AsyncFromSync (take tight finish textToken)
open GeneratorMeta (ascii unpack guarded V key flag num str repack fn hidden link)
open FunctionNew (Store deny)
open SuperMethod (Scope Environment seek FoundMethod)
open Compound.Property (Expression)
open SmSuperAccess (constant hooks)
open SmSuperDelete (Finds receiver enter stack)
open SmSuperHome (Creates creates putMethod)
open SmSuperDelete (ctor superCall method same endCheck)
open SmSuperDispatch (number)
open SmSuperSpread (cls)
open SmTargetCall (loopHead counter)
open SmSuperHome (construct dispatch)
open Proxies
def approved (p : Program) :=
  HarnessSelf.equal (text p.events.sending) (text p.events.checked) &&
  (HarnessSelf.equal (text p.events.received) (text p.events.reading) &&
    (decide (decode p.first = some .own) && (decide (decode p.second = some .inherited) &&
    HarnessSelf.equal (num p.secret) (num p.expected))))

structure Runs (p : Program) : Prop where
  sentArg : text p.events.sending = text p.events.checked
  loaded : text p.events.received = text p.events.reading
  methods : InstanceSteps p.events
  later : StaticSteps p.events
  localObject : Local p.events
  foreign : Imported p
  returns : Result p
  assertion : callSecret (finalHeap p) = some (.normal (num p.expected),finalHeap p)

theorem approved_iff {p} : approved p = true ↔ Runs p := by
  rw [approved,Bool.and_eq_true,Bool.and_eq_true,Bool.and_eq_true,Bool.and_eq_true,
    HarnessSelf.same_iff,HarnessSelf.same_iff,decide_eq_true_eq,decide_eq_true_eq,
    decode_iff,decode_iff,matched]
  constructor
  · rintro ⟨a,b,c,d,e⟩
    exact ⟨a,b,instance_steps _,static_steps _,local_steps _,imported_ok c d,result p,e⟩
  · exact fun t => ⟨t.sentArg,t.loaded,t.foreign.foreign.parsed,t.foreign.next.parsed,t.assertion⟩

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

end JsProof.Test262.SmSuperProxyChain
