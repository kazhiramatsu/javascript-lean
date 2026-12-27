import Test262ScopeEval

/-!
Track the three records relevant to the name read by every probe.
These statements refer to the actual state transitions, independently
of the assertion values.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ScopeEval
open Values Objects

structure Layout (p : Activation) : Prop where
  formal1 : p.outer ≠ p.first.name
  formal2 : p.outer ≠ p.second.name
  dest1 : p.outer ≠ p.first.save.destination
  dest2 : p.outer ≠ p.second.save.destination
  later : ∀ c, p.body = some c → p.outer ≠ c.destination

theorem layout {p : Activation} (ok : p.valid = true) : Layout p := by
  rw [Activation.valid] at ok
  repeat rw [Bool.and_eq_true] at ok
  have full : p.bindings.Nodup := Defaults.Read.unique_iff.mp ok.1.1.1.1.1.1.1.2
  have listed : p.probes = p.saved := of_decide_eq_true ok.1.1.1.1.1.2
  change (p.first.name :: p.second.name :: p.outer :: (p.probes ++ p.target.names)).Nodup at full
  cases full with
  | cons n1 tail =>
    cases tail with
    | cons n2 tail =>
      cases tail with
      | cons n3 _ =>
        rw [listed] at n3
        refine ⟨(n1 _ (.tail _ (.head _))).symm,(n2 _ (.head _)).symm,
          n3 _ (List.mem_append_left _ (.head _)),
          n3 _ (List.mem_append_left _ (.tail _ (.head _))),?_⟩
        intro c given
        apply n3
        apply List.mem_append_left
        rw [Activation.saved,given]
        exact .tail _ (.tail _ (.head _))

def box (v : Datum) : Option ParameterScope.Cell := some (.value v)

structure Tracks (p : Activation) (s : Store) (visible : Option Datum) : Prop where
  outer : s.slot .global p.outer = some (box p.initial)
  free : s.slot .parameter p.outer = none
  localState : s.slot .variable p.outer = visible.map box

variable {p : Activation} {s t : Store} {v : Option Datum} {x : String}

theorem beginning (names : Layout p) : Tracks p p.base none := by
  constructor
  · change Defaults.lookup p.outer ((p.outer,box p.initial) :: _) = _
    rw [Defaults.lookup,ite_eq_left rfl]
  · change Defaults.lookup p.outer [(p.first.name,none),(p.second.name,none)] = _
    rw [Defaults.lookup,ite_eq_right names.formal1,Defaults.lookup,ite_eq_right names.formal2]
    rfl
  · rfl

theorem Tracks.write (old : Tracks p s v) (r : ParameterScope.Region) (away : p.outer ≠ x)
    (cell : ParameterScope.Cell) : Tracks p (s.put r x (some cell)) v := by
  have preserved (reg : ParameterScope.Region) :
      (s.put r x (some cell)).slot reg p.outer = s.slot reg p.outer := by
    by_cases same : reg = r
    · cases same; exact s.put_distinct _ away _
    · exact s.put_elsewhere same _ _ _
  exact ⟨(preserved _).trans old.outer,(preserved _).trans old.free,
    (preserved _).trans old.localState⟩

theorem Tracks.save (old : Tracks p s v) {c : Capture} (away : p.outer ≠ c.destination)
    (write : c.save s chain = some t) : Tracks p t v := by
  obtain ⟨r,_,_,_,rfl⟩ := ParameterScope.assigned write
  exact old.write r away _

theorem Tracks.localBinding (old : Tracks p s v) {d : Inner.Declaration} (same : d.name = p.outer) :
    Tracks p (introduce s d) (some (d.initial.getD .undef)) := by
  refine ⟨(s.put_elsewhere (by decide : ParameterScope.Region.global ≠ .variable)
    _ _ _).trans old.outer,(s.put_elsewhere (by decide : ParameterScope.Region.parameter ≠ .variable)
    _ _ _).trans old.free,?_⟩
  rw [← same]
  exact ParameterScope.Store.put_here ..

theorem Tracks.invoke (old : Tracks p s v) :
    (ParameterScope.Closure.mk chain p.outer).invoke s = some (v.getD p.initial) := by
  cases v with
  | none =>
    exact ParameterScope.invoked_iff.mpr
      ⟨_,.parent old.free (.parent old.localState (.here old.outer)),old.outer⟩
  | some n =>
    exact ParameterScope.invoked_iff.mpr
      ⟨_,.parent old.free (.here old.localState),old.localState⟩
end JsProof.Test262.ScopeEval
