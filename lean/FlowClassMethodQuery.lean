import FlowClassMethodBuild

/-! Two independent reads in a lookup probe use the live heap. A
    successful check additionally certifies descriptor ownership and
    proves the read left the heap unchanged, so the next read can run
    without a reset. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 10000
namespace JsProof.Test262.SuperMethod.MethodFlow
open Values (Text)
open Objects (ObjectId Object)
open GeneratorMeta (V key str)
open ObjectBox (World State)
open AssignmentProperty (Layout declare)
open CompoundAccess (plain constant)
open Flow.Linear (emit effect machine effect_of_implements sequence fetch insist lookup test)
open Flow.Effect (Implements)
open Objects.Compound.Property (Hooks)

def enterChain (strict : Bool) (c : Chain) : Code Scope :=
  .read fun h => fetch (h.node c.home) fun o =>
  insist (decide (o.prototype = some c.middle)) <|
  insist (decide (c.home ≠ c.middle) && decide (c.home ≠ c.first)) <|
  entry strict c.home c.home c.method

theorem enter_chain (strict c) :
    effect (enterChain strict c) c.heap =
      (c.enter strict).map (fun s => (s,c.heap)) := by
  unfold enterChain Chain.enter
  rw [effect]
  cases c.heap.node c.home with
  | none => rfl
  | some obj =>
    dsimp only [fetch,Option.bind_eq_bind,Option.bind_some]
    cases decide (obj.prototype = some c.middle)
    · rfl
    cases (decide (c.home ≠ c.middle) && decide (c.home ≠ c.first))
    · rfl
    exact entry_effect ..

def query (s : Scope) (q : Query) : Code Answer :=
  insist q.valid <|
    (lexical (q.form.frames s)).bind fun f => read plain noCalls f q.name

theorem query_effect (s q h) :
    effect (query s q) h = q.run s h := by
  unfold query Query.run
  rw [test]
  cases q.valid
  · rfl
  dsimp only [guard,ite_true,Option.bind_eq_bind,Option.bind_some]
  rw [sequence,lexical_effect]
  cases seek (q.form.frames s) with
  | none => rfl
  | some f => exact read_effect no_calls f q.name h

def probe (c : Chain) (s : Scope) (q : Query) (wanted : Text) : Code Unit :=
  (query s q).bind fun
    | .normal x =>
      insist (decide (x = data wanted)) <|
      .read fun h =>
        insist (decide (Objects.search h c.middle (.string q.name.text) h.nodes.length =
          some (some ⟨c.owner q,.fresh (data wanted)⟩))) (.done ())
    | _ => .blocked "read failed"

theorem query_frame {s q h t x}
    (ok : effect (query s q) h = some (.normal x,t)) : t = h := by
  rw [query_effect,query_iff] at ok
  obtain ⟨_,_,_,base,_,_,got⟩ := ok
  rw [Objects.get_iff,Objects.get] at got
  generalize Objects.search h base (.string q.name.text) h.nodes.length = answer at got
  cases answer with
  | none => cases got
  | some hit =>
    have frame : ∀ d, (Objects.readDescriptor plain.calls h (.object s.self) d).2 = h := by
      rintro (_ | ⟨_,_,_,_⟩ | ⟨_|_,_,_,_⟩) <;> rfl
    exact (congrArg Prod.snd (Option.some.inj got).symm).trans (frame _)

theorem probe_effect (c s q wanted) :
    effect (probe c s q wanted) c.heap =
      cond (c.check s q wanted) (some ((),c.heap)) none := by
  unfold probe Chain.check Chain.find
  rw [sequence,← query_effect]
  cases done : effect (query s q) c.heap with
  | none => rfl
  | some r =>
    rcases r with ⟨out,t⟩
    cases out with
    | normal x =>
      obtain rfl := query_frame done
      dsimp only [Option.bind_eq_bind,Option.bind_some]
      cases decide (x = data wanted)
      · rfl
      change effect (.read _) c.heap = _
      rw [effect]
      cases decide (Objects.search c.heap c.middle (.string q.name.text) c.heap.nodes.length =
        some (some ⟨c.owner q,.fresh (data wanted)⟩)) <;> rfl
    | _ => rfl

def lookupProbe (strict : Bool) (host : Host) (p : Probe) : Code Unit :=
  (dataChain strict host p.values).bind fun c =>
  (enterChain (host.strict strict) c).bind fun s =>
  (probe c s p.first p.expectedA).bind fun _ =>
    probe c s p.second p.expectedB

theorem lookup_effect (strict host p) :
    effect (lookupProbe strict host p) Delete.initial =
      (p.run strict host).map fun t => ((),t) := by
  unfold lookupProbe Probe.run
  rw [sequence,data_effect]
  cases p.values.build strict host with
  | none => rfl
  | some c =>
    dsimp only [Option.map,Option.bind_eq_bind,Option.bind_some]
    rw [sequence,enter_chain]
    cases c.enter (host.strict strict) with
    | none => rfl
    | some s =>
      dsimp only [Option.map,Option.bind_eq_bind,Option.bind_some]
      rw [sequence,probe_effect]
      cases c.check s p.first p.expectedA
      · rfl
      dsimp only [cond,Option.bind_eq_bind,Option.bind_some]
      rw [probe_effect]
      cases c.check s p.second p.expectedB <;> rfl

end JsProof.Test262.SuperMethod.MethodFlow
