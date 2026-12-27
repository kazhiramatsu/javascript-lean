import Test262SpeciesRead

/-! Method execution witnesses. Map and filter recover the existing
callback traces. Flat and flatMap establish an ordered length check,
a zero-length species request and a depth-one traversal. A failed
preparation or allocation cannot fabricate a later event. -/
set_option backward.match.sparseCases false

namespace JsProof.Test262.SpeciesScripts
open Objects

inductive After (effect : Outcome State Nat → Prop)
    (next : Nat → Realm → Outcome State V → Prop) : Outcome State V → Prop where
  | abrupt : effect (.typeError,t) → After effect next (.typeError,t)
  | raised : effect (.throwValue x,t) → After effect next (.throwValue x,t)
  | normal : effect (.normal a,t) → next a t result → After effect next result

variable {out : Outcome State V} {h t : Realm} {id : ObjectId} {fn : Option V}

theorem after_iff {eval : Option (Outcome State Nat)}
    {effect : Outcome State Nat → Prop} {call : Nat → Realm → Option (Outcome State V)}
    {next : Nat → Realm → Outcome State V → Prop}
    (first : ∀ r, eval = some r ↔ effect r)
    (run : ∀ a t, call a t = some out ↔ next a t out) :
    (eval.bind fun result => Outcome.bind result call) = some out ↔ After effect next out := by
  constructor
  · intro ok
    obtain ⟨⟨tag,t⟩,seen,rest⟩ := Assign.bind_some_iff.mp ok
    cases tag with
    | typeError => cases rest; exact .abrupt ((first _).mp seen)
    | throwValue => cases rest; exact .raised ((first _).mp seen)
    | normal a => exact .normal ((first _).mp seen) ((run a t).mp rest)
  · intro ok
    cases ok with
    | abrupt seen | raised seen => rw [(first _).mpr seen]; rfl
    | normal seen rest => rw [(first _).mpr seen]; exact (run _ _).mpr rest

def Fills (id : ObjectId) (fn : Option V) (len dest : Nat) (u : Realm) (out : Outcome State V) : Prop :=
  ∃ result, bounded (mapper id dest fn) id u 0 len = some result ∧
    Outcome.map (fun _ => Value.object dest) result = out

def Flattens (h : Realm) (id : ObjectId) (fn : Option V) (out : Outcome State V) : Prop :=
  After (fun seen => measure h id = some seen)
    (fun len t result =>
      if fn.any (fun f => !callable t f) then (Objects.Completion.typeError,t) = result
      else After (ArraySpecies.Creates species t id 0) (Fills id fn len) result)
    out

theorem flatten_iff : flatten h id fn = some out ↔ Flattens h id fn out := by
  rw [flatten,Flattens]
  apply after_iff (fun _ => Iff.rfl)
  intro len t
  split
  · exact ⟨Option.some.inj,congrArg some⟩
  · apply after_iff (fun _ => allocates_iff)
    intro dest u
    constructor
    · intro done
      obtain ⟨r,seen,eq⟩ := Assign.map_some done
      exact ⟨r,seen,eq⟩
    · rintro ⟨r,seen,rfl⟩
      rw [seen]
      rfl

def Traced (h : Realm) (id : ObjectId) (m : ArrayCallback.Method) (cb : V) (out : Outcome State V) : Prop :=
  ∃ tr, ArrayCallback.Executes ops h ⟨m,.object id,cb,none⟩ tr ∧ tr.events.length ≤ budget ∧
    (tr.result,tr.heap) = out

def Applies (h : Realm) (id : ObjectId) (fn : Option V) (m : Method) (out : Outcome State V) : Prop :=
  match m,fn with
  | .map,some cb => Traced h id .map cb out
  | .filter,some cb => Traced h id .filter cb out
  | .flat,none | .flatMap,some _ => Flattens h id fn out
  | _,_ => False

theorem apply_iff {m : Method} : apply h id fn m = some out ↔ Applies h id fn m out := by
  cases m <;> cases fn
  · exact ⟨(fun eq => by cases eq),(fun bad => by cases bad)⟩
  · exact ArrayCallback.invoke_iff
  · exact ⟨(fun eq => by cases eq),(fun bad => by cases bad)⟩
  · exact ArrayCallback.invoke_iff
  · exact flatten_iff
  · exact ⟨(fun eq => by cases eq),(fun bad => by cases bad)⟩
  · exact ⟨(fun eq => by cases eq),(fun bad => by cases bad)⟩
  · exact flatten_iff

def Called (h : Realm) (c : Call) (out : Outcome State V) : Prop :=
  Installed c.method ∧ ∃ i f t, c.input h = some (i,f,t) ∧ Applies t i f c.method out

theorem call_iff {c : Call} : c.run h = some out ↔ Called h c out := by
  constructor
  · intro ok
    obtain ⟨⟨i,f,t⟩,ready,ran⟩ := Assign.bind_some_iff.mp ok
    exact ⟨installed _,_,_,_,ready,apply_iff.mp ran⟩
  · rintro ⟨_,i,f,t,ready,ran⟩
    exact Assign.bind_some_iff.mpr ⟨_,ready,apply_iff.mpr ran⟩

theorem Called.unique {a b : Outcome State V} {c : Call} (first : Called h c a)
    (second : Called h c b) : a = b :=
  Option.some.inj ((call_iff.mpr first).symm.trans (call_iff.mpr second))

end JsProof.Test262.SpeciesScripts
