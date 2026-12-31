import Test262SmClassMembersNames

/-!
Evaluate each for-of assertion between the actual next result and the following pull. Previously selected objects are tested by identity, with a separate terminal done result and a closed iterator.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.SmClassMembers
open Objects
open Values (Text)
open JsProof.Test262.Runtime (Tokens Lexeme)
open AsyncFromSync (take tight finish textToken)
open GeneratorMeta (ascii unpack guarded V key flag num str repack fn hidden link)
open FunctionNew (Store deny)
open SmSuperSpread (cls)

open SmSuperDispatch (number)

open Objects.Iteration

open IteratorResult (doneKey valueKey)
abbrev method := Indexed.plain (S:=Unit) SmSuperSpread.layout
abbrev World := Indexed.World Unit

def presence (h : Store) (i : Nat) (b : Bool) : Option Unit := do
  guard (SmSuperSpread.method h i (key "hasOwnProperty") 11)
  let o ← h.node i
  guard (HarnessSelf.equal (flag (o.own (key "prototype")).isSome) (flag b))

def Presence (h : Store) (i : Nat) (b : Bool) :=
  Indexed.read h i (key "hasOwnProperty") = some (.object 11) ∧
  IntrinsicOwn.Present h i (key "prototype") b

theorem presence_iff {h i b} : presence h i b = some () ↔ Presence h i b := by
  constructor
  · intro ok
    obtain ⟨_,check,a⟩ := unpack ok
    obtain ⟨o,node,got⟩ := unpack a
    have same := (HarnessSelf.same_iff _ _).mp (guarded got)
    cases same
    exact ⟨SmSuperSpread.method_iff.mp (guarded check),o,node,rfl⟩
  · rintro ⟨method,o,node,answer⟩
    refine repack (held (SmSuperSpread.method_iff.mpr method)) (repack node ?_)
    apply held
    exact (HarnessSelf.same_iff _ _).mpr (congrArg flag answer)

def visit (b : Bool) (w : World) : List Nat → Option World
  | [] => do
    let (j,t) ← Indexed.next method w
    let .primitive (.flag true) ← Indexed.read t.heap j doneKey | none
    pure t
  | f::fs => do
    let (j,t) ← Indexed.next method w
    let .primitive (.flag false) ← Indexed.read t.heap j doneKey | none
    guard (SmSuperSpread.method t.heap j valueKey f)
    let () ← presence t.heap f b
    visit b t fs

inductive Visited (b : Bool) : World → List Nat → World → Prop where
  | stop : Indexed.Step method w (j,t) →
      Indexed.read t.heap j doneKey = some (flag true) → Visited b w [] t
  | more : Indexed.Step method w (j,t) →
      Indexed.read t.heap j doneKey = some (flag false) →
      Indexed.read t.heap j valueKey = some (.object f) →
      Presence t.heap f b → Visited b t fs z → Visited b w (f::fs) z

theorem visit_iff {b w fs z} : visit b w fs = some z ↔ Visited b w fs z := by
  constructor
  · induction fs generalizing w with
    | nil =>
      intro ok
      obtain ⟨⟨_,_⟩,ran,a⟩ := unpack ok
      obtain ⟨d,hit,eq⟩ := unpack a
      cases d with
      | primitive v =>
        cases v with
        | flag done =>
          cases done <;> cases eq
          exact .stop (Indexed.step_iff.mp ran) hit
        | _ => cases eq
      | _ => cases eq
    | cons f fs ih =>
      intro ok
      obtain ⟨⟨_,_⟩,ran,a⟩ := unpack ok
      obtain ⟨d,hit,eq⟩ := unpack a
      cases d with
      | primitive v =>
        cases v with
        | flag done =>
          cases done with
          | true => cases eq
          | false =>
            obtain ⟨_,check,exec⟩ := unpack eq
            obtain ⟨⟨⟩,probe,rest⟩ := unpack exec
            exact .more (Indexed.step_iff.mp ran) hit (SmSuperSpread.method_iff.mp (guarded check))
              (presence_iff.mp probe) (ih rest)
        | _ => cases eq
      | _ => cases eq
  · intro ok
    induction ok with
    | stop step done => exact repack (Indexed.step_iff.mpr step) (repack done rfl)
    | more step live got has _ ih =>
      exact repack (Indexed.step_iff.mpr step) (repack live
        (repack (held (SmSuperSpread.method_iff.mpr got)) (repack (presence_iff.mpr has) ih)))

theorem Visited.collected {b w fs z} (ok : Visited b w fs z) :
    Indexed.Collected method w (fs.map Value.object) z := by
  induction ok with
  | stop next done => exact .stop next done
  | more next live val _ _ ih => exact .more next live val ih

def exercise (h : Store) (x : Nat) (g : Group) : Option Store := do
  let (ids,t) ← gather h x g.queries
  let (a,u) ← SmSuperSpread.array t (ids.map Value.object)
  guard (SmSuperSpread.method u a SmSuperSpread.symbol 5)
  guard (SmSuperSpread.method (u.allocate SmSuperSpread.iterator).2 u.nodes.length (key "next") 7)
  let z ← visit g.expected (SmSuperSpread.start u a) ids
  pure z.heap

def Exercised (h : Store) (x : Nat) (g : Group) (r : Store) :=
  ∃ ids t a u z, Gathered x h g.queries ids t ∧ SmSuperSpread.Allocated t (ids.map Value.object) a u ∧
    SmSuperSpread.Spread u a g.queries.length (ids.map Value.object) z ∧
    Visited g.expected (SmSuperSpread.start u a) ids z ∧
    z.cursor.source = none ∧ r = z.heap

theorem exercise_iff {h x g r} : exercise h x g = some r ↔ Exercised h x g r := by
  constructor
  · intro ok
    obtain ⟨⟨ids,t⟩,items,a⟩ := unpack ok
    obtain ⟨⟨arr,u⟩,made,b⟩ := unpack a
    obtain ⟨_,values,c⟩ := unpack b
    obtain ⟨_,next,d⟩ := unpack c
    obtain ⟨z,run,done⟩ := unpack d
    cases done
    have visits := visit_iff.mp run
    have spread : SmSuperSpread.Spread u arr g.queries.length (ids.map Value.object) z := by
      refine ⟨SmSuperSpread.method_iff.mp (guarded values),SmSuperSpread.method_iff.mp (guarded next),
        visits.collected,?_⟩
      rw [List.length_map,(gather_iff.mp items).count]
      exact Nat.lt_succ_self _
    exact ⟨ids,t,arr,u,z,gather_iff.mp items,SmSuperSpread.array_iff.mp made,spread,visits,spread.done,rfl⟩
  · rintro ⟨_,_,_,_,_,items,made,spread,visits,_,rfl⟩
    exact repack (gather_iff.mpr items) (repack (SmSuperSpread.array_iff.mpr made)
      (repack (held (SmSuperSpread.method_iff.mpr spread.values))
      (repack (held (SmSuperSpread.method_iff.mpr spread.next)) (repack (visit_iff.mpr visits) rfl))))

end JsProof.Test262.SmClassMembers
