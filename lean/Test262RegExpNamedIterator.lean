import Test262RegExpNamedIteratorRead

/-! Complete Script check for named capture iteration and validators. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 24000

namespace JsProof.Test262.RegExpNamedIterator
open StringScripts (World Binding)

structure Delta where
  nodes : List Objects.Object
  locals : List Binding
  deriving Lean.ToExpr

def base (p : Program) : World := (setup p.names).getD RegExpProtocol.initial

def image (h u : World) : Delta := ⟨u.nodes.drop h.nodes.length,u.extra.locals⟩

def resume (h : World) (d : Delta) : World :=
  { h with nodes := h.nodes ++ d.nodes, extra.locals := d.locals }

structure Frame where
  raw : Values.Text
  id : Objects.ObjectId
  pattern : RegExpNamedSeparator.Literal
  matcher : Objects.ObjectId
  iterator : Objects.ObjectId
  subject : Values.Text
  offset : Nat
  array : Objects.ObjectId
  size : Nat
  delta : Delta
  deriving Lean.ToExpr

def save (h : World) (c : Active) : Frame :=
  ⟨c.site.raw,c.site.id,c.site.pattern,c.iterator.matcher.id,c.iterator.id,c.iterator.source,
    c.iterator.offset,c.array,c.size,image h c.heap⟩

def restore (h : World) (f : Frame) : Active :=
  ⟨⟨f.raw,f.id,{slots := [(f.id,[103])]},f.pattern⟩,
    ⟨f.iterator,⟨f.matcher,some f.raw,some [103]⟩,f.subject,[103],f.offset⟩,
    f.array,f.size,resume h f.delta⟩

def openCall (n : Names) (h : World) : List Row → Option (Option Active)
  | [] => some none
  | r :: _ => (build n h r).map some

def closeCall (h : World) : Option Active → Option World
  | some c => finish c
  | none => some h

theorem complete (opened : openCall n h rs = some c) (closed : closeCall h c = some t) :
    run n h (rs.take 1) = some t := by
  cases rs with
  | nil => cases opened;exact closed
  | cons r rest =>
    obtain ⟨x,built,hex⟩ := Objects.Assign.map_some (show (build n h r).map some = some c from opened)
    cases hex
    change finish x = some t at closed
    change ((build n h r).bind finish).bind (fun t => some t) = some t
    rw [built]
    change (finish x).bind _ = _
    rw [closed]
    rfl

structure Points where
  first : Option Frame
  midway : Delta
  second : Option Frame
  deriving Lean.ToExpr

def proposal (p : Program) : Option Points := do
  let h ← setup p.names
  let a ← openCall p.names h p.rows
  let t ← closeCall h a
  let b ← openCall p.names t (p.rows.drop 1)
  return ⟨a.map (save h),image h t,b.map (save t)⟩

theorem staged {p : Program} {t : World} {a b : Option Active}
    (ne : p.rows.isEmpty = false) (init : setup p.names = some (base p))
    (opened : openCall p.names (base p) p.rows = some a)
    (closed : closeCall (base p) a = some t)
    (opened' : openCall p.names t (p.rows.drop 1) = some b)
    (rest : ((closeCall t b).bind fun u => run p.names u ((p.rows.drop 1).drop 1)).isSome =
        true) : check p = true := by
  have first := complete opened closed
  have tail : (run p.names t (p.rows.drop 1)).isSome = true := by
    cases last : closeCall t b with
    | none => rw [last] at rest;cases rest
    | some u =>
      have finalStep := complete opened' last
      have cut := WorldReplay.continue_after (step p.names) t
        ((p.rows.drop 1).take 1) ((p.rows.drop 1).drop 1)
      unfold run at finalStep
      rw [List.take_append_drop,finalStep] at cut
      rw [last] at rest
      rw [run,cut]
      exact rest
  unfold run at first
  have cut := WorldReplay.continue_after (step p.names) (base p) (p.rows.take 1) (p.rows.drop 1)
  rw [List.take_append_drop,first] at cut
  rw [check,ne,init]
  change (WorldReplay.run (step p.names) (base p) p.rows).isSome = true
  rw [cut]
  exact tail

def Pass (strict : Bool) (effective : String) : Prop :=
  ∃ a b ts p, LexedWith (RegExpArrowScan.lexCut a b) strict effective ts ∧
    parse ts = some p ∧ Verified p

theorem pass_cut {src header body a b : String} {ts : Lex.Tokens}
    {program : Program} {strict : Bool}
    (bind : src = header ++ body) (comment : headerOK header = true)
    (tokens : RegExpArrowScan.lexCut a b body = .ok ts) (parsed : parse ts = some program)
    (ok : check program = true) : Pass strict (script strict src) :=
  ⟨a,b,ts,program,lexedWith _ bind comment tokens strict,parsed,verified ok⟩

end JsProof.Test262.RegExpNamedIterator
