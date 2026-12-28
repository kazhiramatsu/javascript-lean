import ObjectRegExpInputs

/-! Invert normal construction without consulting expected results.
The matcher slots originate in two successful conversions in order.
Either conversion may instead throw, with the exact intermediate heap.
The final syntax test is unreachable in both abrupt branches. -/
set_option backward.match.sparseCases false
namespace JsProof.Objects.RegExpInputs
open RegExpConstructor (Ops raw protoKey Converted convert convert_iff ready zero)
open RegExpMatchAll (Matcher)
open RegExpFault (diagnose)
open RegExpExec (lastKey)
variable {S : Type} {ops : Ops S} {proto i : ObjectId} {p f : Value} {h u : Heap S}

def Origin (ops : Ops S) (p f : Value) (h : Heap S) (m : Matcher) (u : Heap S) :=
  ∃ t a j b s c flags d,
    ops.strings.isRegExp h p = some (.normal false,t) ∧ unbranded ops p = true ∧
    Get ops.getter t ops.ctor protoKey (.object ops.ctor) ops.fuel (.normal (.object ops.proto),a) ∧
    a.allocate (raw ops.proto) = (j,b) ∧ a.node j = none ∧ b.node j = some (raw ops.proto) ∧
    Converted ops b p (.normal s,c) ∧ Converted ops c f (.normal flags,d) ∧
    diagnose s flags = none ∧ ops.accepts s flags = true ∧
    Set ops.setter d j lastKey zero (.object j) ops.fuel (.normal true,u) ∧ m = ready j s flags

theorem origin (hit : Ran ops proto p f h (.normal m,u)) : Origin ops p f h m u := by
  cases hit with
  | @normal matched t _ first step =>
    obtain ⟨enabled,path⟩ := step
    cases matched with
    | true => cases enabled
    | false =>
      cases path with
      | @normal v a _ get installed =>
        obtain ⟨eq,fresh,node,init⟩ := installed
        subst v
        cases init with
        | @normal s c _ pattern more =>
          cases more with
          | @normal flags d _ options final =>
            cases final with
            | written valid wrote =>
              obtain ⟨accepts,done⟩ := wrote
              cases done with
              | @normal ok w _ set eq =>
                cases ok with
                | false => cases eq
                | true =>
                  cases eq
                  exact ⟨t,a,_,_,s,c,flags,d,first,enabled,get,rfl,fresh,node,pattern,
                    options,valid,accepts,set,rfl⟩

theorem pattern_throws (bad : convert ops h p = some (.throwValue e,u))
    (proto i : ObjectId) (f : Value) :
    init ops proto i p f h = some (.throwValue e,u) :=
  init_iff.mpr (.thrown (convert_iff.mp bad))

theorem flags_throw (pattern : convert ops h p = some (.normal s,t))
    (bad : convert ops t f = some (.throwValue e,u)) (proto i : ObjectId) :
    init ops proto i p f h = some (.throwValue e,u) :=
  init_iff.mpr (.normal (convert_iff.mp pattern) (.thrown (convert_iff.mp bad)))

theorem query_throws (bad : ops.strings.isRegExp h p = some (.throwValue e,u))
    (proto : ObjectId) (f : Value) :
    run ops proto p f h = some (.throwValue e,u) :=
  run_iff.mpr (.thrown bad)

theorem interrupted {A : Type} (hit : Ran ops proto p f h (.throwValue e,u))
    (next : Matcher → Heap S → Option (Outcome S A)) :
    Outcome.after (run ops proto p f h) next = some (.throwValue e,u) :=
  Outcome.abort (run_iff.mpr hit) _

end JsProof.Objects.RegExpInputs
