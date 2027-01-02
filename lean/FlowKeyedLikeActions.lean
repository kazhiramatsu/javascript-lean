import FlowKeyedLikeCapture

/-!
A method failure and a throwing next block at different positions.
The generator and array forms have distinct closing behavior. Compare
a generator yield against the existing resumption relation for every
strictness mode and supplied value.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.KeyedLikeComposition
open Objects Flow.Linear KeyedLike
open GeneratorMeta (V key flag num repack unpack guarded)
open KeyedTable (Binding)
open KeyedCombine (Call)
open KeyedConstructorComposition (patch patch_eq fresh fresh_eq)
open KeyedConstruction (ask_store)
open ObjectBox (World)
open KeyedGate (Trace)
open KeyedSet (Enough)
variable {s t : KeyedLike.State} {a u : KeyedTable.State} {h : World}
  {i : ObjectId} {v : V} {arg : Instance} {r : Keyed.Record} {table : Keyed.Table}
  {c : Call} {fuel : Nat} {cmd : Cmd} {xs ys : List Cmd} {p : KeyedLike.Program}
  {strict helpers : Bool}


def has (v : V) : List Branch → Code Iter Bool
  | [] => .blocked "membership branch has no answer"
  | b::bs => .read fun _ => if b.hits v then .done b.result else has v bs

theorem has_eq (v : V) (bs : List Branch) (cur : Iter) :
    effect (has v bs) cur = (do return (← hasResult v bs,cur)) := by
  induction bs with
  | nil => rfl
  | cons b bs ih =>
    rw [has,effect,hasResult]
    split
    · rfl
    · exact ih

def keys (h : World) : Keys → Code Iter Unit
  | .failCall => .blocked "keys call threw"
  | .failNext => .write .pendingThrow (.done ())
  | .generator vs => .write (.suspended true vs) (.done ())
  | .values vs =>
    let xs := vs.map Objects.Value.primitive
    ask (isolate {heap := h} (KeyedTableComposition.literalArray xs)) fun
      | (.object i,s) =>
        ask (KeyedCombineComposition.arrayReads s i xs) fun _ => .write (.values xs) (.done ())
      | _ => .blocked "expected iterator source array"

theorem keys_eq (h : World) (kind : Keys) (cur : Iter) :
    store (keys h kind) cur = openKeys h kind := by
  cases kind with
  | values vs =>
    rw [keys,ask_store,Query.run,KeyedTableComposition.literal_eq,openKeys]
    apply continue_eq;rintro ⟨v,s⟩
    cases v with
    | object =>
      dsimp only
      rw [ask_store,KeyedCombineComposition.array_eq];rfl
    | _ => rfl
  | _ => rfl

def pull : Code Iter (Option V) :=
  .read fun cur =>
    match cur with
    | .fresh => .blocked "iterator has not opened"
    | .pendingThrow => .blocked "next threw"
    | .suspended _ (v::vs) => .write (.suspended false vs) (.done (some (.primitive v)))
    | .values (v::vs) => .write (.values vs) (.done (some v))
    | _ => .write .completed (.done none)

theorem pull_eq (cur : Iter) : effect pull cur = KeyedLike.next cur := by
  cases cur with
  | suspended _ ds => cases ds <;> rfl
  | values vs => cases vs <;> rfl
  | _ => rfl

theorem yields {first : Bool} {ds : List Values.Datum} {more : Iter}
    (ran : Trace pull (.suspended first ds) (some v) more) :
    ∃ tail, more = .suspended false tail ∧
      ∀ h strict sent, GeneratorMethod.Resumed h sent (suspended strict first ds)
        ⟨h,suspended strict false tail,.normal ⟨v,false⟩⟩ := by
  rw [Trace,trace_iff,pull_eq] at ran
  exact generator_next ran

def closePlan : Code Iter Unit :=
  .read fun cur =>
    match cur with
    | .values _ => .done ()
    | .suspended .. => .write .completed (.done ())
    | _ => .blocked "iterator cannot close"

theorem close_eq (cur : Iter) : store closePlan cur = KeyedLike.close cur := by
  cases cur <;> rfl

def actions (h : World) (arg : Instance) (xs : Keyed.Table) : KeyedSet.Actions Iter :=
  ⟨fun _ => xs,fun v => has v arg.shape.has,keys h arg.shape.keys,pull,closePlan⟩

theorem hooks (h : World) (arg : Instance) (xs : Keyed.Table) :
    KeyedSet.Models (actions h arg xs) (KeyedLike.hooks h arg xs) :=
  ⟨fun _ => rfl,fun v s => has_eq v arg.shape.has s,keys_eq h arg.shape.keys,pull_eq,close_eq⟩

end JsProof.Test262.KeyedLikeComposition
