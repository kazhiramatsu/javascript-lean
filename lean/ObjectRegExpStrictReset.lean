import ObjectRegExpReplace

/-! A global match or replacement throws before the first exec when
lastIndex is an own non-writable data property. This also covers a
write of +0 over +0. Nothing depends on the collector fuel, renderer
or the potential matches. -/
set_option backward.match.sparseCases false
namespace JsProof.Objects.RegExpReset
open Values (Text)
open RegExpExec (lastKey)
open RegExpQuery (Written zero)
open RegExpMatches (Ops request)

variable {S : Type} {ops : Ops S} {h t : Heap S} {i : ObjectId}
  {v : Value} {s fs : Text}

def Readable (ops : Ops S) (h : Heap S) (s : Text) :=
  Strings.Coerced ops.exec.strings h (.primitive (.text s)) .string
    ops.exec.strings.codec.asText (.normal s,h)

theorem text {s : Text} (ok : Strings.allowed s = true) (ops : Ops S) (h : Heap S) :
    Readable ops h s := by
  refine .value (Conversion.Exotic.run_iff.mp rfl) ?_
  change (if Strings.allowed s then some (Completion.normal s) else none) = _
  rw [ite_eq_left ok]

def Barrier (h : Heap S) (i : ObjectId) (v : Value) : Prop :=
  ∃ o e c, h.node i = some o ∧ o.own lastKey = some (.data v false e c)

theorem denied (enough : 0 < ops.exec.fuel) (fixed : Barrier h i v) :
    Written ops.exec h i zero (.typeError,h) := by
  obtain ⟨o,e,c,node,prop⟩ := fixed
  apply RegExpQuery.strict_iff.mp
  apply RegExpQuery.rejected
  cases eq : ops.exec.fuel with
  | zero => rw [eq] at enough; cases enough
  | succ n => exact ⟨_,.own node prop,.readonly⟩

structure Gate (ops : Ops S) (h : Heap S) (i : ObjectId) (fs : Text)
    (t : Heap S) (v : Value) : Prop where
  access : RegExpFlags.Accessed ops.exec.getter ops.flagsGetter ops.exec.fuel h i
    Strings.Protocol.flags (.normal (.primitive (.text fs)),t)
  flags : Readable ops t fs
  global : fs.contains 103 = true
  enough : 0 < ops.exec.fuel
  fixed : Barrier t i v

theorem matching (arg : Readable ops h s) (ready : Gate ops h i fs t v) :
    RegExpMatches.Executed ops h (.object i) (.primitive (.text s)) (.typeError,t) :=
  .normal arg (.normal ready.access (.normal ready.flags (RegExpMatches.choose_iff.mp
    (RegExpMatches.initial_failure ready.global (denied ready.enough ready.fixed)))))

theorem no_scan (ready : Gate ops h i fs t v) (s : Text) (n : Nat) :
    RegExpReplace.Scanned ops.exec (request i s fs) n t (.typeError,t) := by
  have yes : (request i s fs).global = true := ready.global
  rw [RegExpReplace.Scanned,ite_eq_left yes]
  exact .typeError (denied ready.enough ready.fixed)

theorem replacing (arg : Readable ops h s) (ready : Gate ops h i fs t v)
    (prepared : RegExpReplace.Prepared ops h r (.normal m,h)) (render : RegExpReplace.Renderer S) :
    RegExpReplace.Executed ops render h (.object i) (.primitive (.text s)) r (.typeError,t) :=
  .normal arg (.normal prepared (.normal ready.access (.normal ready.flags
    (.typeError (no_scan ready s _)))))

end JsProof.Objects.RegExpReset
