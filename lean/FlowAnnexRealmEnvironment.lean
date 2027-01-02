import FlowAnnexRealmBlock

/-!
A second Script in the same realm might fail declaration checks
before any write. A successful declaration first reserves the TDZ
cell and then initializes it. The lexical record takes precedence over
a surviving global property, including during the TDZ.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.AnnexRealmComposition
open Objects Flow.Linear
open AnnexEval (V Literal)
open GeneratorMeta (num key str ascii)
open AnnexRealm (Env Answer initial prior name functionValue lexicalSite blockSite canDeclare
  reserveGlobal boundGlobal)
open AnnexEvalComposition (Trace bind_iff then_iff done_iff)
variable {s t : Env} {v w : V} {strict : Bool} {result : Answer}


def read : Code Env Answer :=
  .read fun s => match LexicalInit.lookup lexicalSite s.lexical with
  | some ⟨_,.tdz⟩ => .done .beforeInit
  | some ⟨_,.initialized v⟩ => .done (.found v)
  | none =>
    match s.visible.own name with
    | none => .done .missing
    | some (.data v ..) => .done (.found v)
    | some (.accessor ..) => .blocked "accessor outside the data path"

theorem read_eq (s : Env) : effect read s = (AnnexRealm.resolve s).map fun a => (a,s) := by
  rw [read,effect,AnnexRealm.resolve]
  cases LexicalInit.lookup lexicalSite s.lexical with
  | some b => cases b with | mk _ k => cases k <;> rfl
  | none =>
    cases s.visible.own name with
    | none => rfl
    | some d => cases d <;> rfl

theorem read_iff : Trace read s result t ↔ AnnexRealm.resolve s = some result ∧ t = s := by
  rw [Trace,trace_iff,read_eq]
  cases AnnexRealm.resolve s with
  | none => exact ⟨fun h => (nomatch h),fun h => nomatch h.1⟩
  | some a =>
    exact ⟨fun h => by cases h;exact ⟨rfl,rfl⟩,fun ⟨e,f⟩ => by cases e;cases f;rfl⟩

def permits : Code Env Bool :=
  .read fun s => match LexicalInit.lookup lexicalSite s.lexical with
  | some _ => .done false
  | none => .read fun t => match t.visible.own name with
    | none => .done true
    | some d => .done d.configurable

theorem permits_eq (s : Env) : effect permits s = some (canDeclare s,s) := by
  rw [permits,effect,canDeclare]
  cases LexicalInit.lookup lexicalSite s.lexical with
  | some _ => rfl
  | none =>
    dsimp only [effect,AnnexRealm.restricted]
    cases s.visible.own name with
    | none => rfl
    | some d =>
      change some (d.configurable,s) = some ((true && !(!d.configurable)),s)
      cases d.configurable <;> rfl

def reserve : Code Env Unit := modify reserveGlobal

def cells : Projection LexicalInit.Store Env :=
  projection Env.lexical (fun s c => {s with lexical := c})
    (fun _ _ => rfl) (fun _ => rfl) (fun _ _ _ => rfl)

def initializeCell (v : V) := cells.lift id (update (LexicalInit.install lexicalSite v))

theorem before_init (s : Env) :
    Trace reserve s () (reserveGlobal s) ∧ Trace read (reserveGlobal s) .beforeInit (reserveGlobal s) :=
  ⟨store_trace.mpr (modify_eq ..),read_iff.mpr ⟨AnnexRealm.reserved _,rfl⟩⟩

theorem init_eq (s : Env) (v : V) :
    store (initializeCell v) (reserveGlobal s) = some (boundGlobal s v) := by
  rw [initializeCell,AnnexEvalComposition.lift_store,update_eq]
  rfl

def evaluate (v : V) : Code Env Bool :=
  permits.bind fun ok =>
    if ok then reserve.bind fun _ => (initializeCell v).bind fun _ => .done true
    else .done false

theorem evaluate_eq (s : Env) (v : V) :
    effect (evaluate v) s =
      some (canDeclare s,if canDeclare s then boundGlobal s v else s) := by
  rw [evaluate,AnnexLocalComposition.next (permits_eq _)]
  cases canDeclare s with
  | false => rfl
  | true =>
    rw [ite_eq_left rfl,AnnexLocalComposition.proceed (store_trace.mp (before_init s).1),
      AnnexLocalComposition.proceed (init_eq ..)]
    rfl

theorem accepted : Trace (evaluate v) s true t ↔ AnnexRealm.evaluate s v = some (.ok t) := by
  rw [Trace,trace_iff,evaluate_eq,AnnexRealm.execute]
  cases canDeclare s with
  | false => exact ⟨fun h => (nomatch h),fun h => nomatch h⟩
  | true => exact ⟨fun h => by cases h;rfl,fun h => by cases h;rfl⟩

theorem rejected :
    Trace (evaluate v) s false t ↔ AnnexRealm.evaluate s v = some .syntax ∧ t = s := by
  rw [Trace,trace_iff,evaluate_eq,AnnexRealm.execute]
  cases canDeclare s with
  | true => exact ⟨fun h => (nomatch h),fun h => nomatch h.1⟩
  | false => exact ⟨fun h => by cases h;exact ⟨rfl,rfl⟩,fun ⟨_,e⟩ => by cases e;rfl⟩

theorem once (s : Env) (v w : V) :
    Trace (evaluate w) (boundGlobal s v) false (boundGlobal s v) := by
  rw [Trace,trace_iff,evaluate_eq,(AnnexRealm.shadowed ..).2.2];rfl

end JsProof.Test262.AnnexRealmComposition
