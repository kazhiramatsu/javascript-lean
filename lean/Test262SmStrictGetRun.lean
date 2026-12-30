import Test262SmStrictGetRelay

/-!
The two receiver-checking getters and the trap body have no heap-changing steps after their assertions. Reuse their pure outcomes at the two spelling sites. The prototype updates and all array iterator advances retain their actual successor heaps.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.SmStrictGet
open Objects
open Values (Text)
open JsProof.Test262.Runtime (Tokens Lexeme)
open AsyncFromSync (take tight finish textToken)
open GeneratorMeta (ascii unpack guarded)

open GeneratorMeta (V key flag num str repack)
open AsyncFromSync (numberToken booleanToken)


open SmStrictReceiver (Store calls initial proto)
open Objects.Iteration

open SmStrictPut (Elements realm expr same)
open Assign (indexKey)

open SmStrictPut (drain Walk consumed)

def perform (b : Body) (x : V) (h : Store) : Option Store := do
  let (p,g,u) ← setup x h
  localRead x u p g b.first b.before
  let (q,t) ← attach .trap u p
  intercepted x t p q b
  localRead x t p g b.first b.retained
  let (r,w) ← attach .relay t p
  through x w p r b
  localRead x w p g b.first b.after
  pure w

structure Sequence (b : Body) (x : V) (h w : Store) (p g : Nat) (u t : Store)
    (q r : Proxy) : Prop where
  began : ∃ a, Lineage.objectGet realm h x = some (.normal (.object p),a) ∧ Defined a p g u
  original : Local x u p g b.first b.before
  installed : Attached .trap u p q t
  trap : Reaches x t p q "key" ∧ b.expectedKey = ascii "key" ∧
      Twice b.intercepted (Dispatch x t q b)
  afterTrap : Local x t p g b.first b.retained
  changed : Attached .relay t p r w
  target : Reaches x w p r "getter2" ∧ Twice b.forwarded (Relay x w r b)
  afterRelay : Local x w p g b.first b.after

theorem sequence {b x h w} (ok : perform b x h = some w) :
    ∃ p g u t q r, Sequence b x h w p g u t q r := by
  obtain ⟨⟨p,g,u⟩,setup,ok⟩ := unpack ok
  obtain ⟨⟨⟩,a,ok⟩ := unpack ok
  obtain ⟨⟨q,t⟩,put,ok⟩ := unpack ok
  obtain ⟨⟨⟩,trap,ok⟩ := unpack ok
  obtain ⟨⟨⟩,c,ok⟩ := unpack ok
  obtain ⟨⟨r,v⟩,replace,ok⟩ := unpack ok
  obtain ⟨⟨⟩,relay,ok⟩ := unpack ok
  obtain ⟨⟨⟩,d,ok⟩ := unpack ok
  cases ok
  exact ⟨p,g,u,t,q,r,started setup,local_get a,attached put,traps trap,local_get c,
    attached replace,forwards relay,local_get d⟩

def approved (p : Program) := (drain p.items (perform p.code)).isSome

def Runs (p : Program) :=
  ∃ t, Walk p.items (perform p.code) t ∧ t.cursor.source = none

theorem approved_iff {p} : approved p = true ↔ Runs p := by
  constructor
  · intro ok
    unfold approved at ok
    cases r : drain p.items (perform p.code) with
    | none => rw [r] at ok;cases ok
    | some t => exact ⟨t,consumed r⟩
  · rintro ⟨t,steps,_⟩
    unfold approved drain
    rw [steps.run];rfl

theorem Runs.each {p : Program} (ok : Runs p) {x} (mem : x ∈ p.items.values) :
    ∃ j u w i g a t q r, ArrayBody.active u j x ∧ Sequence p.code x u.heap w i g a t q r := by
  obtain ⟨_,walk,_⟩ := ok
  obtain ⟨j,u,w,a,b⟩ := SmStrictPut.reached walk mem
  obtain ⟨_,_,_,_,_,_,e⟩ := sequence b
  exact ⟨_,_,_,_,_,_,_,_,_,a,e⟩

end JsProof.Test262.SmStrictGet
