import Test262EvalMetaRun

/-!
Static rejection precedes all writes, computed key conversion and argument evaluation. Only the new SyntaxError and the explicit catch update follow it. Repeating the failing eval in another caller emits a fresh object.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.EvalMeta
open Values (Text)
open GeneratorMeta (V key ascii num str unpack repack)
open Objects (Object Descriptor)
open JsProof.Test262.Runtime (Tokens Lexeme)
open AsyncFromSync (take textToken numberToken)
open FunctionAccess (Mode)
open GeneratorMeta (World poisonCall fn link hidden)
open EvalResult (Site Engine)
open FunctionNew.Read (Reader)
open EvalScopes (Call)

open ScopeEval (allowed)

theorem permit {p : Prop} [Decidable p] (ok : p) : (guard p : Option Unit) = some () := by
  simp only [guard,ok]
  rfl

inductive SiteKind where
  | top | arrow | ordinary | method
  deriving Lean.ToExpr, DecidableEq

def SiteKind.env : SiteKind → SiteInfo
  | .top => ⟨.script,0⟩
  | .arrow => ⟨.script,1⟩
  | .ordinary => ⟨.ordinary .undef,0⟩
  | .method => ⟨.method homeId (.object homeId),0⟩

inductive Handler where
  | caught | check | discard
  deriving Lean.ToExpr, DecidableEq

structure Attempt where
  kind : SiteKind
  direct : Bool
  source : Text
  handler : Handler
  deriving Lean.ToExpr

def Attempt.call (p : Attempt) : Call := ⟨p.direct,p.source⟩

def fault : Object := {prototype := some syntaxProto}

def delivered (handler : Handler) (h : Heap) :=
  let (i,t) := h.allocate fault
  if handler = Handler.caught then save t (.object i) else t

def blocked (a : Attempt) (h : Heap) : Option Heap := do
  let b ← inner a.source
  let _ ← violation a.kind.env a.direct b
  let (i,t) := h.allocate fault
  let (.normal ctor,_) ← Objects.get unexpected t i (key "constructor")
    (.object i) t.nodes.length | none
  guard (ctor = .object syntaxCtor)
  guard (!h.extra.marker && !h.extra.called)
  pure (delivered a.handler h)

structure Blocked (a : Attempt) (h t : Heap) : Prop where
  reason : ∃ b reason, inner a.source = some b ∧
    Classes.FieldEval.Violation (a.kind.env.env a.direct) b.syntaxView reason
  error : ∃ u, Objects.Get unexpected (h.allocate fault).2 (h.allocate fault).1 (key "constructor")
    (.object (h.allocate fault).1) (h.allocate fault).2.nodes.length
    (.normal (.object syntaxCtor),u)
  clean : (!h.extra.marker && !h.extra.called) = true
  result : t = delivered a.handler h

theorem blocked_iff {a h t} : blocked a h = some t ↔ Blocked a h t := by
  constructor
  · intro ok
    obtain ⟨b,inside,ok⟩ := unpack ok
    obtain ⟨r,bad,ok⟩ := unpack ok
    obtain ⟨⟨c,u⟩,read,ok⟩ := unpack ok
    cases c with
    | normal v =>
      obtain ⟨_,same,ok⟩ := unpack ok
      obtain ⟨_,empty,ok⟩ := unpack ok
      cases ok
      cases allowed same
      exact ⟨⟨b,r,inside,reason_iff.mp bad⟩,⟨u,Objects.get_iff.mpr read⟩,allowed empty,rfl⟩
    | _ => cases ok
  · intro ok
    obtain ⟨_,_,inside,why⟩ := ok.reason
    obtain ⟨_,read⟩ := ok.error
    rw [ok.result]
    exact repack inside (repack (reason_iff.mpr why) (repack (Objects.get_iff.mp read)
      (repack (permit rfl) (repack (permit ok.clean) rfl))))

theorem Blocked.early {a h t} (w : Blocked a h t) (caller) :
    (∃ b, Recovered a.source b) ∧ Runs a.kind.env caller a.call h .syntaxError h ∧
      t.extra.marker = false ∧ t.extra.called = false := by
  obtain ⟨b,r,parsed,bad⟩ := w.reason
  have clean := w.clean
  have both : h.extra.marker = false ∧ h.extra.called = false := by
    cases x : h.extra.marker <;> cases y : h.extra.called <;>
      simp only [x,y] at clean <;> first | exact ⟨rfl,rfl⟩ | cases clean
  refine ⟨⟨b,recovered parsed⟩,syntax_first parsed (reason_iff.mpr bad),?_⟩
  rw [w.result,delivered]
  cases a.handler <;> exact both

theorem Blocked.preserved {a h t} (w : Blocked a h t) :
    h.node (h.allocate fault).1 = none ∧ t.node (h.allocate fault).1 = some fault ∧
    ∀ i obj, h.node i = some obj → t.node i = some obj := by
  rw [w.result,delivered]
  cases a.handler <;> exact ⟨Objects.Heap.allocate_fresh h fault,Objects.Heap.node_allocate h fault,
    fun _ _ hit => Objects.Heap.allocate_preserves hit fault⟩

theorem Blocked.caught {a h t} (w : Blocked a h t) (mode : a.handler = .caught) :
    t.extra.assigned = .object (h.allocate fault).1 := by
  rw [w.result,delivered,mode]
  rfl

def reset (h : Heap) := save h (.primitive .null)

theorem two_errors {a b h t u} (first : Blocked a h t) (second : Blocked b (reset t) u) :
    (h.allocate fault).1 ≠ ((reset t).allocate fault).1 := by
  have earlier : (reset t).node (h.allocate fault).1 = some fault := first.preserved.2.1
  intro eq
  rw [eq,second.preserved.1] at earlier
  cases earlier

end JsProof.Test262.EvalMeta
