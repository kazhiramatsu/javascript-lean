import Test262SmClassPrototypeBuild

/-!
Interleaved array iteration for class-valued inputs. The next iterator step consumes the whole heap produced by the preceding client while preserving its cursor. A final done result is required.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.SmClassPrototype
open Objects
open Values (Text)
open JsProof.Test262.Runtime (Tokens Lexeme)
open AsyncFromSync (take tight finish textToken booleanToken)
open GeneratorMeta (ascii unpack guarded V key flag num str repack fn hidden link)
open FunctionNew (Store deny)
open Objects.Iteration
open SmClassMembers (held)


open IteratorResult (doneKey valueKey)

abbrev World := Indexed.World Unit
abbrev method := Indexed.plain (S:=Unit) SmSuperSpread.layout
abbrev Body := Store → Nat → Option Store
abbrev Specification := Store → Nat → Store → Prop

def visit (act : Body) (w : World) : List Nat → Option World
  | [] => do
    let (j,t) ← Indexed.next method w
    let () ← verify t.heap j "done" (flag true)
    pure t
  | i::is => do
    let (j,t) ← Indexed.next method w
    let () ← verify t.heap j "done" (flag false)
    let () ← verify t.heap j "value" (.object i)
    let h ← act t.heap i
    visit act {t with heap:=h} is

inductive Visited (spec : Specification) : World → List Nat → World → Prop where
  | stop : Indexed.Step method w (j,t) →
      Indexed.read t.heap j doneKey = some (flag true) → Visited spec w [] t
  | more : Indexed.Step method w (j,t) →
      Indexed.read t.heap j doneKey = some (flag false) →
      Indexed.read t.heap j valueKey = some (.object i) → spec t.heap i h →
      Visited spec {t with heap:=h} is z → Visited spec w (i::is) z

theorem visit_iff {act : Body} {spec : Specification}
    (exactly : ∀ {h i t}, act h i = some t ↔ spec h i t) {w xs z} :
    visit act w xs = some z ↔ Visited spec w xs z := by
  constructor
  · induction xs generalizing w with
    | nil =>
      intro ok
      obtain ⟨⟨_,_⟩,hit,ok⟩ := unpack ok
      obtain ⟨⟨⟩,read,done⟩ := unpack ok
      cases done
      exact .stop (Indexed.step_iff.mp hit) (verify_iff.mp read)
    | cons i is ih =>
      intro ok
      obtain ⟨⟨_,_⟩,hit,ok⟩ := unpack ok
      obtain ⟨⟨⟩,read,ok⟩ := unpack ok
      obtain ⟨⟨⟩,value,ok⟩ := unpack ok
      obtain ⟨_,effect,rest⟩ := unpack ok
      exact .more (Indexed.step_iff.mp hit) (verify_iff.mp read) (verify_iff.mp value)
        (exactly.mp effect) (ih rest)
  · intro ok
    induction ok with
    | stop step read =>
      exact repack (Indexed.step_iff.mpr step) (repack (verify_iff.mpr read) rfl)
    | more step read value effect _ ih =>
      exact repack (Indexed.step_iff.mpr step) (repack (verify_iff.mpr read)
        (repack (verify_iff.mpr value) (repack (exactly.mpr effect) ih)))

theorem Visited.last {spec w xs t} (ok : Visited spec w xs t) :
    ∃ base j, Indexed.Step method base (j,t) ∧ Indexed.read t.heap j doneKey = some (flag true) := by
  induction ok with
  | stop a b => exact ⟨_,_,a,b⟩
  | more _ _ _ _ _ ih => exact ih

def loop (act : Body) (h : Store) (xs : List Nat) : Option World := do
  let (j,t) ← SmSuperSpread.array h (xs.map Value.object)
  guard (SmSuperSpread.method t j SmSuperSpread.symbol 5)
  guard (SmSuperSpread.method (t.allocate SmSuperSpread.iterator).2 t.nodes.length (key "next") 7)
  visit act (SmSuperSpread.start t j) xs

def Loop (spec : Specification) (h : Store) (xs : List Nat) (w : World) :=
  ∃ j t, SmSuperSpread.Allocated h (xs.map Value.object) j t ∧
    Indexed.read t j SmSuperSpread.symbol = some (.object 5) ∧
    Indexed.read (t.allocate SmSuperSpread.iterator).2 t.nodes.length (key "next") = some (.object 7) ∧
    Visited spec (SmSuperSpread.start t j) xs w

theorem loop_iff {act : Body} {spec : Specification}
    (exactly : ∀ {h i t}, act h i = some t ↔ spec h i t) {h xs w} :
    loop act h xs = some w ↔ Loop spec h xs w := by
  constructor
  · intro ok
    obtain ⟨⟨j,t⟩,array,ok⟩ := unpack ok
    obtain ⟨_,values,ok⟩ := unpack ok
    obtain ⟨_,next,done⟩ := unpack ok
    exact ⟨_,_,SmSuperSpread.array_iff.mp array,SmSuperSpread.method_iff.mp (guarded values),
      SmSuperSpread.method_iff.mp (guarded next),(visit_iff exactly).mp done⟩
  · rintro ⟨_,_,array,values,next,visits⟩
    exact repack (SmSuperSpread.array_iff.mpr array) (repack (held (SmSuperSpread.method_iff.mpr values))
      (repack (held (SmSuperSpread.method_iff.mpr next)) ((visit_iff exactly).mpr visits)))

end JsProof.Test262.SmClassPrototype
