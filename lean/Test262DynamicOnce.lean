import Test262DynamicOnceGraph

/-!
An external dependency, a Module importing itself and a Script importing itself as a Module. Every legal back-to-back loader order has a successful execution. Every interleaving preserving the two projected orders gives the same postconditions and a single notification. The one-record host is an explicit assumption when Script and Module referrers differ.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.DynamicOnce
open Modules (File)
open ModuleDynamic (returned)

structure Complete (k : Profile) (name : String) (p : Client) (w : World)
    (a b : Schedule) (ids : List Address) : Prop where
  published : drain k name p ids = some (loaded w,ids.map reply)
  evaluated : (loaded w).evaluations = 1
  top : (loaded w).promise.lookup 0 = some (.settled returned)
  count : ids.length = k.count
  clean : Done k p w (ids.map reply) a b

structure Execution (k : Profile) (strict : Bool) (files : List File)
    (name : String) (p : Client) (w : World) : Prop where
  sources : Parsed k strict files name p
  javascript : Modules.fileFormat name = some .javascript
  same : Modules.Parse.ascii p.path = some name
  once : execute k name p = some w
  effects : Effects k name p w
  complete : ∀ a b ids, Answers k a b ids → Complete k name p w a b ids

def Verified (k : Profile) (strict : Bool) (files : List File) :=
  ∃ name p w, Execution k strict files name p w

theorem verified {k files} (ok : check k files = true) : ∀ strict, Verified k strict files := by
  intro strict
  unfold check at ok
  cases source : read k files with
  | none => rw [source] at ok; cases ok
  | some pair =>
    obtain ⟨name,p⟩ := pair
    rw [source] at ok
    change valid k name p = true at ok
    rw [valid,Bool.and_eq_true,Bool.and_eq_true] at ok
    obtain ⟨w,run,done⟩ := effects ok.2
    have path := of_decide_eq_true ok.1.2
    refine ⟨name,p,w,parsed source strict,of_decide_eq_true ok.1.1,path,run,done,?_⟩
    intro a b ids order
    exact ⟨serviced path run ids,rfl,rfl,order.count,done.done order⟩

theorem Execution.progress {k strict files name p w}
    (h : Execution k strict files name p w) (a b : Schedule) :
    ∃ ids, Answers k a b ids ∧ Complete k name p w a b ids :=
  ⟨_,possible k a b,h.complete _ _ _ (possible k a b)⟩

theorem Execution.post {k strict files name p w} (h : Execution k strict files name p w) :
    ModuleGlobal.readData p.property w.global.props = some (number p.expected) ∧
    ∀ ids, drain k name p ids = some (loaded w,ids.map reply) := by
  have same := (Harness.same_iff _ _).mp h.effects.expected
  exact ⟨h.effects.post.trans (congrArg some same),serviced h.same h.once⟩

theorem Execution.twice {strict files name p w}
    (h : Execution .scriptSelf strict files name p w) :
    ModuleGlobal.readData p.property (before p.property .scriptSelf).props = some (number 1) ∧
    ModuleGlobal.readData p.property w.global.props = some (number 2) ∧
    w.listeners = [true,false] := ⟨(uninitialized _).2.2,h.effects.post,h.effects.observes⟩

theorem Execution.single {files name p w}
    (h : Execution .moduleSelf true files name p w) :
    ModuleGlobal.readData p.property w.global.props = some (number 1) ∧
    w.listeners = [true] := ⟨h.effects.post,h.effects.observes⟩

-- A truthy marker makes an accidental replay observable immediately
-- at the dependency's first conditional throw site.
theorem Execution.replay_guard {strict files name p w}
    (h : Execution .dependency strict files name p w)
    (nonzero : (number p.expected).truth = true) :
    ModuleGlobal.observe w.global.props p.property .falsy = some false := by
  rw [ModuleGlobal.observe,h.post.1,Option.bind_eq_bind,Option.bind_some]
  change some (!(number p.expected).truth) = _
  rw [nonzero]; rfl

theorem Execution.same_cache {k strict files name p w}
    (h : Execution k strict files name p w) (xs ys : List Address) :
    ∃ c, drain k name p xs = some (c,xs.map reply) ∧
      subsequent p name none c ys = some (c,ys.map reply) ∧
      c.evaluations = 1 ∧ c.cell = some w :=
  ⟨_,h.post.2 xs,repeatable h.same none w ys,rfl,rfl⟩

inductive ScriptKind where
  | dependency
  | self
  deriving Repr

def ScriptKind.profile : ScriptKind → Profile
  | .dependency => .dependency
  | .self => .scriptSelf

-- Both Script forms execute their final then($DONE, $DONE) call.
-- In the self-importing form this requires a true Script flag.
def result (k : ScriptKind) (p : Client) : Option Async.Value := do
  let s ← script k.profile p.property
  let [observe] := s.listeners | none
  let e ← start observe
  guard observe
  let some (.pending []) := e.lookup 6 | none
  return .promise 6

theorem returnedPromise (k : ScriptKind) (p : Client) : result k p = some (.promise 6) := by
  rw [result,before_module]
  cases k <;> rfl

def Pass (k : ScriptKind) (strict : Bool) (files : List File) :=
  ∃ name p w, Execution k.profile strict files name p w ∧ result k p = some (.promise 6)

def ModulePass (files : List File) := Verified .moduleSelf true files

theorem sound {k files} (ok : check (ScriptKind.profile k) files = true) :
    ∀ strict, Pass k strict files := by
  intro strict
  obtain ⟨name,p,w,h⟩ := verified ok strict
  exact ⟨name,p,w,h,returnedPromise k p⟩

theorem moduleSound {files} (ok : check .moduleSelf files = true) :
    ModulePass files := verified ok true

end JsProof.Test262.DynamicOnce
