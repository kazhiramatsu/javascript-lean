import JModelArraySearchReads

/-!
A proxy access appends the property name to the current log array,
then checks the target descriptor in the resulting heap. A getter
access uses the original receiver. Both cover the length Get as well
as all indexed Gets from the same trial.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.JSCert.Registered.SearchIncludes
open Test262 Test262.ArrayIncludes SearchWalk
open IteratorCells (Memory literal)
open IteratorCells.Id (global)
open Objects.Assign (indexKey lengthKey)
open GeneratorMeta (key num)
open ArrayThis (checkedField)
variable {h z : Memory} {a : Trap} {x : Logged} {e : ArrayIncludes.Effect} {c : ArrayIncludes.Check}

def LoggedRead (a : Trap) : Evidence := fun h k v t =>
  Objects.Get IteratorCells.invoke h handler (key "get") (.object handler) h.nodes.length
    (.normal (.object trapId),h) ∧
  ∃ s o i pushed, k = .string s ∧ a.answer s = some v ∧
    Objects.Get IteratorCells.invoke h global (key "calls") (.object global)
      h.nodes.length (.normal (.object i),h) ∧
    Flow.VM.Trace Flow.Linear.expansion
      (Flow.VM.start (Flow.EditSchedule.invoke (ArrayMethods.edit IteratorMutate.edit)
        (ArrayEdge.push i [.primitive (.text s)]) 2) h)
      (Flow.VM.start (.done (.normal pushed)) t) ∧
    t.node target = some o ∧ Objects.Proxies.honorsRead v (o.own k) = true

theorem proxy : Sound a.lookup proxyId (LoggedRead a) := by
  intro h k x t get
  obtain ⟨handlerRead,s,o,eq,put,answer,found,valid⟩ := ArrayIncludes.read get
  obtain ⟨i,log,_,n,result,exec,bound⟩ := recorded put
  exact ⟨handlerRead,s,o,i,result,eq,answer,log,
    ArrayMethods.edit_iff.mpr ⟨n,exec,bound⟩,found,valid⟩

def Log (a : Trap) (h : Memory) (x : Logged) (t : Memory) :=
  ∃ i u, reset h = some (i,u) ∧ h.node i = none ∧
    Observed a.lookup (LoggedRead a) u proxyId x.check t ∧ mark t i x.keys = true ∧
    let (j,v) := t.allocate (literal (x.keys.map fun s => some (.text s)))
    Objects.Get IteratorCells.invoke t global (key "calls") (.object global)
      t.nodes.length (.normal (.object i),t) ∧
    Objects.Get IteratorCells.invoke t i lengthKey (.object i) t.nodes.length
      (.normal (num x.keys.length),t) ∧
    ∃ n, Objects.Iteration.Indexed.size v i = some n ∧ n ≤ 16 ∧ ∀ k, k < n → ∃ value,
      Objects.Get IteratorCells.invoke v i (indexKey k) (.object i) v.nodes.length
        (.normal value,v) ∧
      Objects.Get IteratorCells.invoke v j (indexKey k) (.object j) v.nodes.length
        (.normal value,v)

theorem log_iff : Log a h x z ↔ LoggedCall a h x z := by
  constructor
  · rintro ⟨i,u,init,_,go,ok,_⟩
    exact ⟨i,u,init,(observed_iff proxy).mp go,ok⟩
  · rintro ⟨i,u,init,go,ok⟩
    obtain ⟨_,fresh,_⟩ := empty_log init
    exact ⟨i,u,init,fresh,(observed_iff proxy).mpr go,ok,compared ok⟩

def Access (e : ArrayIncludes.Effect) (i : Objects.ObjectId) : Evidence := fun h k v t =>
  Objects.Get (calls e i) h i k (.object i) h.nodes.length (.normal v,t)

theorem getter {i : Objects.ObjectId} : Sound (access e i) i (Access e i) :=
  fun {_ _ _ _} ok => ordinary ok

def Fresh (e : ArrayIncludes.Effect) (h : Memory) (c : ArrayIncludes.Check) (t : Memory) :=
  ∃ i u, create h = some (i,u) ∧ checkedField u global (key "obj") (.object i) = true ∧
    (∃ a b, h.node i = none ∧ h.allocate IteratorCells.plain = (i,a) ∧
      define a i lengthKey = some b ∧
      Objects.Set IteratorCells.invoke b global (key "obj") (.object i) (.object global)
        b.nodes.length (.normal true,u)) ∧
    Observed (access e i) (Access e i) u i c t

theorem fresh_iff : Fresh e h c z ↔ FreshCall e h c z := by
  constructor
  · rintro ⟨i,u,init,get,_,ran⟩
    exact ⟨i,u,init,get,(observed_iff getter).mp ran⟩
  · rintro ⟨i,u,init,get,ran⟩
    exact ⟨i,u,init,get,initialized init,(observed_iff getter).mpr ran⟩

def Seen : ArrayIncludes.Program → Memory → Prop
  | .nullish xs,t => originalAccess = true ∧
      (∀ p, p ∈ xs → (p.1 = .undef ∨ p.1 = .null) ∧
        Replay (ops (fun _ _ _ => none)) original (direct p) ⟨.typeError,original,[]⟩) ∧ t = original
  | .proxy a xs,t => Series.Path (Log a) ArrayIncludes.start xs t
  | .accessor e xs field,t => Series.Path (Fresh e) blank xs t ∧ observe t field = true ∧
      ∃ i, Objects.Get IteratorCells.invoke t global (key "obj") (.object global)
          t.nodes.length (.normal (.object i),t) ∧
        Objects.Get IteratorCells.invoke t i (indexKey field.1) (.object i)
          t.nodes.length (.normal (.primitive field.2),t)

theorem seen_iff {p} : Seen p z ↔ Complete p z := by
  cases p with
  | nullish xs =>
    exact and_congr_right fun _ => and_congr
      (forall_congr' fun _ => forall_congr' fun _ => and_congr_right fun _ => replay_iff) Iff.rfl
  | proxy a xs => exact (sequence_iff (one := LoggedCall a) (two := Log a) log_iff).symm
  | accessor =>
    constructor
    · rintro ⟨run,ok,_⟩
      exact ⟨(sequence_iff fresh_iff).mpr run,ok⟩
    · rintro ⟨run,ok⟩
      exact ⟨(sequence_iff fresh_iff).mp run,ok,writes_visible ok⟩

theorem file {W Q R : Type} {sys : Flow.System W Q R} {s : W} {mode helper : Bool} {src : String} :
    Pass helper mode src ↔ Accepted sys s lexAll parse mode src
      (fun p => helper = p.helper ∧ ∃ z, Seen p z) :=
  Series.file fun _ => and_congr_right fun _ => exists_congr fun _ => seen_iff.symm

end JsProof.JSCert.Registered.SearchIncludes
