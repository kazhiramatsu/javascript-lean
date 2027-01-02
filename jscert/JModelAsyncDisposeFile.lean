import JModelAsyncDisposeClient

/-!
The file reader selects a surface, descriptor or async-helper client.
All start at the same intrinsic chain. Only the async-helper branch
pushes reactions. In that branch a completed trace includes the
observed call receiver, zero arguments and all posted job payloads.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.JSCert.Registered.Disposal
open Test262 AsyncMachine AsyncDispose
open GeneratorMeta (ascii)
open Flow.Linear (Cell Code)

def kind : Code GeneratorMeta.World Values.Text :=
  .read fun g => .done (if (g.role disposeFn).callable then ascii "function" else ascii "object")

variable {W : Type} {w : W}

def Seen (w : W) : AsyncDispose.Program → Prop
  | .typeOf expected => Ends (Cell.right.embed kind) (w,graph) expected (w,graph)
  | .instance =>
    ∃ c t, Ends (Cell.right.embed (openRequest .absent)) (w,empty) c (w,t) ∧
      synchronous .absent c t = true ∧ Ends (Cell.right.embed (prototype c.address)) (w,t) true (w,t)
  | .probe k q =>
    ∃ d t, Ends (Cell.right.embed (GeneratorMetaComposition.probe (owner k) (field k) q))
      (w,graph) d (w,t)
  | .call p vals =>
    ∃ u jobs v, Session w p (vals.map Objects.Value.primitive) u jobs v ∧
      v.extra.deliveries = jobs ∧ jobs.map (fun j => j.1.kind) = p.order ∧
      v.extra.calls = [(returnFn,.object p.receiver,[])]

theorem seen {p : AsyncDispose.Program} : Seen w p ↔ Checked p := by
  cases p with
  | typeOf expected =>
    rw [Seen,preserved,and_iff_right rfl,relation,kind,Flow.Runs.read_iff,Flow.Runs.done_iff,
      and_iff_left rfl]
    rfl
  | «instance» =>
    constructor
    · rintro ⟨c,t,run,sync,read⟩
      exact ⟨c,t,launched.mp (preserved.mp run).2,sync,member.mp (preserved.mp read).2⟩
    · rintro ⟨c,t,h,sync,inside⟩
      exact ⟨c,t,preserved.mpr ⟨rfl,launched.mpr h⟩,sync,preserved.mpr ⟨rfl,member.mpr inside⟩⟩
  | probe k q =>
    constructor
    · rintro ⟨d,t,h⟩
      exact ⟨d,t,probe.mp (preserved.mp h).2⟩
    · rintro ⟨d,t,h⟩
      exact ⟨d,t,preserved.mpr ⟨rfl,probe.mpr h⟩⟩
  | call plan vals =>
    constructor
    · rintro ⟨u,jobs,v,run,_⟩
      exact ⟨v,(session (w:=w)).mp ⟨u,jobs,run⟩⟩
    · rintro ⟨v,h⟩
      obtain ⟨u,jobs,run⟩ := (session (w:=w)).mpr h
      obtain ⟨_,eq,kinds⟩ := order run
      obtain ⟨_,_,_,_,_,_,_,calls⟩ := receipt run
      exact ⟨u,jobs,v,run,eq,kinds,calls⟩

theorem file {Q R : Type} {sys : Flow.System W Q R} {profile : AsyncDispose.Profile}
    {mode : Bool} {src : String} :
    AsyncDispose.Pass profile mode src ↔
      Accepted sys w AsyncDispose.lexAll AsyncDispose.parse mode src
        (fun p => p.profile = profile ∧ Ends (Cell.right.embed locate)
          (w,realm true) () (w,realm true) ∧ Seen w p) := by
  rw [accepted_iff]
  constructor
  · rintro ⟨ts,p,lex,read,tag,fields,h⟩
    exact ⟨ts,p,lex,read,tag,preserved.mpr ⟨rfl,located.mpr ⟨fields,rfl⟩⟩,seen.mpr h⟩
  · rintro ⟨ts,p,lex,read,tag,fields,h⟩
    exact ⟨ts,p,lex,read,tag,(located.mp (preserved.mp fields).2).1,seen.mp h⟩

end JsProof.JSCert.Registered.Disposal
