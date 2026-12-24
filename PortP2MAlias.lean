import Lean

open Lean Elab Command in
elab "p2m_alias " a:str n:str : command => do
  let env ← getEnv
  let full := n.getString.toName
  let tgt := if env.contains full then some full else (let p := mkPrivateName env full; if env.contains p then some p else none)
  match tgt with
  | some t => modifyEnv fun env => addAlias env a.getString.toName t
  | none => pure ()
