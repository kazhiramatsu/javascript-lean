import ObjectKeyedInsertGate

/-!
Operational judgments for the two methods. In a missing-key branch
there is one callback invocation with receiver undefined and argument
list [canonicalKey]. The second lookup uses the post-call table.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 10000
namespace JsProof.Objects.Keyed
open Values

namespace Insert
variable {S : Type}

inductive Finishes (ops : Methods S) (s : S) (o : Owner) (i : ObjectId) (k : Value) :
    Completion Value → Response S → Prop
  | thrown : Finishes ops s o i k (.throwValue e) ⟨.abrupt,.throwValue e,s⟩
  | typeError : Finishes ops s o i k .typeError ⟨.abrupt,.typeError,s⟩
  | append : ops.table s i = some (o.kind,xs) → lookup k xs = none →
      Finishes ops s o i k (.normal v) (commit ops s o i xs k v .append)
  | replace : ops.table s i = some (o.kind,xs) → lookup k xs = some old →
      Finishes ops s o i k (.normal v) (commit ops s o i xs k v .replace)

inductive Missing (ops : Methods S) (s : S) (q : Request) (i : ObjectId)
    (xs : Table) (k : Value) : Response S → Prop
  | direct : q.op = .direct →
      Missing ops s q i xs k (commit ops s q.owner i xs k q.argument .direct)
  | computed : q.op = .computed → ops.call s q.argument .undef [k] = some (result,t) →
      Finishes ops t q.owner i k result r → Missing ops s q i xs k r

inductive Executes (ops : Methods S) (s : S) (q : Request) : Response S → Prop
  | receiver : (¬ HasSlot (slots ops s) q.owner.kind q.receiver) →
      Executes ops s q (error s .receiver)
  | weakKey : Target ops s q.owner q.receiver i xs → acceptedKey ops s q = none →
      Executes ops s q (error s .weakKey)
  | callback : Target ops s q.owner q.receiver i xs → acceptedKey ops s q = some k →
      usable ops s q = false → Executes ops s q (error s .callback)
  | hit : Target ops s q.owner q.receiver i xs → acceptedKey ops s q = some k →
      usable ops s q = true → lookup k xs = some v → Executes ops s q ⟨.hit,.normal v,s⟩
  | missing : Target ops s q.owner q.receiver i xs → acceptedKey ops s q = some k →
      usable ops s q = true → lookup k xs = none → Missing ops s q i xs k r →
      Executes ops s q r


variable {ops : Methods S} {s t : S} {q : Request}
  {o : Owner} {i : ObjectId} {xs : Table} {k v : Value} {r : Response S}

theorem after_iff {result : Completion Value} :
    after ops s o i k result = some r ↔ Finishes ops s o i k result r := by
  constructor
  · intro ok
    cases result with
    | typeError => cases ok;exact .typeError
    | throwValue => cases ok;exact .thrown
    | normal v =>
      obtain ⟨⟨b,ys⟩,found,more⟩ := Assign.bind_some_iff.mp ok
      obtain ⟨_,eq,done⟩ := Assign.bind_some_iff.mp more
      by_cases same : b = o.kind
      · rw [same] at found
        cases done
        cases lookup : Keyed.lookup k ys with
        | none => exact .append found lookup
        | some old => exact .replace found lookup
      · rw [decide_eq_false same] at eq;cases eq
  · intro spec
    cases spec with
    | thrown | typeError => rfl
    | append found absent | replace found absent =>
      rw [after]
      refine Assign.bind_some_iff.mpr ⟨_,found,?_⟩
      dsimp only
      rw [decide_eq_true rfl,absent];rfl

theorem miss_iff :
    miss ops s q i xs k = some r ↔ Missing ops s q i xs k r := by
  constructor
  · intro ok
    unfold miss at ok
    cases tag : q.op <;> rw [tag] at ok
    · cases ok;exact .direct tag
    · obtain ⟨⟨result,t⟩,called,done⟩ := Assign.bind_some_iff.mp ok
      exact .computed tag called (after_iff.mp done)
  · intro spec
    cases spec with
    | direct eq => rw [miss,eq]
    | computed eq called done =>
      rw [miss,eq]
      exact Assign.bind_some_iff.mpr ⟨_,called,after_iff.mpr done⟩

theorem run_iff : run ops s q = some r ↔ Executes ops s q r := by
  constructor
  · intro ok
    rw [run,validation] at ok
    cases located : locate ops s q.owner q.receiver with
    | none => rw [located] at ok;cases ok;exact .receiver (locate_none.mp located)
    | some pair =>
      obtain ⟨i,xs⟩ := pair
      have target := locate_iff.mp located
      rw [located] at ok
      cases key : acceptedKey ops s q with
      | none => rw [key] at ok;cases ok;exact .weakKey target key
      | some k =>
        rw [key] at ok
        cases valid : usable ops s q with
        | false => rw [valid] at ok;cases ok;exact .callback target key valid
        | true =>
          rw [valid] at ok
          dsimp only at ok
          rw [ite_eq_left (show true = true from rfl)] at ok
          dsimp only at ok
          cases hit : lookup k xs with
          | none => rw [hit] at ok;exact .missing target key valid hit (miss_iff.mp ok)
          | some _ => rw [hit] at ok;cases ok;exact .hit target key valid hit
  · intro spec
    cases spec with
    | receiver no => exact receiver_first no
    | weakKey target no => rw [run,locate_iff.mpr target,validation,no]
    | callback target key no => rw [run,locate_iff.mpr target,validation,key,no];rfl
    | hit target key valid hit => rw [run,locate_iff.mpr target,validation,key,valid];dsimp only;rw [ite_eq_left (show true = true from rfl)];dsimp only;rw [hit]
    | missing target key valid absent more =>
      rw [run,locate_iff.mpr target,validation,key,valid];dsimp only;rw [ite_eq_left (show true = true from rfl)];dsimp only;rw [absent]
      exact miss_iff.mpr more

end Insert

end JsProof.Objects.Keyed
