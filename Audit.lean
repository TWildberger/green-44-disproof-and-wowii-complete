/-
Copyright 2026 Tyler Wildberger.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Solution
public meta import Lean.Util.CollectAxioms

/-!
# Compile-Time Specification, Axiom, and Declaration-Skeleton Audit (`Audit.lean`)

Verifies at elaboration time that:
1. All twelve public theorems in `Solution.lean` (`Green44.green_44_disproved`, `conjecture326`,
   `conjecture21`, `conjecture22`, `conjecture26`, `conjecture28`, `conjecture128`,
   `conjecture193`, `conjecture202`, `conjecture204`, `conjecture212`, and `conjecture401a`)
   depend strictly on standard Lean axioms inside `{propext, Classical.choice, Quot.sound}`
   (`0` custom or unpermitted axioms, `0` proof placeholders, `0` compiler-trust tactics).
2. Every declaration segment in `Challenge.lean` from `@[expose] public section` through the end of
   the file appears byte-for-byte verbatim and in exact order inside `Solution.lean`.
-/

@[expose] public section

open Lean Elab Command

run_cmd do
  let targets : List Name := [
    ``Green44.green_44_disproved,
    ``WrittenOnTheWallII.GraphConjecture326.conjecture326,
    ``WrittenOnTheWallII.GraphConjecture21.conjecture21,
    ``WrittenOnTheWallII.GraphConjecture22.conjecture22,
    ``WrittenOnTheWallII.GraphConjecture26.conjecture26,
    ``WrittenOnTheWallII.GraphConjecture28.conjecture28,
    ``WrittenOnTheWallII.GraphConjecture128.conjecture128,
    ``WrittenOnTheWallII.GraphConjecture193.conjecture193,
    ``WrittenOnTheWallII.GraphConjecture202.conjecture202,
    ``WrittenOnTheWallII.GraphConjecture204.conjecture204,
    ``WrittenOnTheWallII.GraphConjecture212.conjecture212,
    ``WrittenOnTheWallII.GraphConjecture401a.conjecture401a
  ]
  let allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  for thm in targets do
    let axioms ← collectAxioms thm
    for ax in axioms do
      if ax ∉ allowed then
        throwError m!"Disallowed axiom in {thm}: {ax}"
  let thisFile : System.FilePath := ⟨← getFileName⟩
  let baseDir : System.FilePath := thisFile.parent.getD ⟨"."⟩
  let chalSrc ← IO.FS.readFile (baseDir / "Challenge.lean")
  let solSrc ← IO.FS.readFile (baseDir / "Solution.lean")
  let startTag := "@[expose] public section"
  let stubSep := ":" ++ "= by\n  " ++ "sor" ++ "ry"
  match (chalSrc.splitOn startTag).drop 1, (solSrc.splitOn startTag).drop 1 with
  | [cBody], [sBody] =>
    let stubs := cBody.splitOn stubSep
    if stubs.length != 13 then
      throwError m!"Expected 12 challenge theorems (13 segments), found {stubs.length} segments"
    let mut cursor := sBody
    for idx in [:stubs.length] do
      let seg := stubs[idx]!
      if idx == 0 then
        if !(cursor.startsWith (seg ++ ":= by\n")) then
          throwError "Initial declaration prefix in Solution.lean diverges from Challenge.lean!"
        cursor := (cursor.drop (seg.length + ":= by\n".length)).toString
      else if idx + 1 < stubs.length then
        let needle := seg ++ ":= by\n"
        match cursor.splitOn needle with
        | _proofLine :: rest =>
          if rest.isEmpty then
            throwError m!"Missing declaration segment {idx} in Solution.lean!"
          cursor := String.intercalate needle rest
        | [] => throwError m!"Declaration segment {idx} missing in Solution.lean!"
      else
        if !(cursor.endsWith seg) then
          throwError "Trailing end-of-namespace block in Solution.lean diverges from Challenge.lean!"
  | _, _ =>
    throwError "Expected single `@[expose] public section` block in Challenge.lean and Solution.lean"

#check Green44.green_44_disproved
#check WrittenOnTheWallII.GraphConjecture326.conjecture326
#check WrittenOnTheWallII.GraphConjecture21.conjecture21
#check WrittenOnTheWallII.GraphConjecture22.conjecture22
#check WrittenOnTheWallII.GraphConjecture26.conjecture26
#check WrittenOnTheWallII.GraphConjecture28.conjecture28
#check WrittenOnTheWallII.GraphConjecture128.conjecture128
#check WrittenOnTheWallII.GraphConjecture193.conjecture193
#check WrittenOnTheWallII.GraphConjecture202.conjecture202
#check WrittenOnTheWallII.GraphConjecture204.conjecture204
#check WrittenOnTheWallII.GraphConjecture212.conjecture212
#check WrittenOnTheWallII.GraphConjecture401a.conjecture401a
#print axioms Green44.green_44_disproved
#print axioms WrittenOnTheWallII.GraphConjecture326.conjecture326
#print axioms WrittenOnTheWallII.GraphConjecture21.conjecture21
#print axioms WrittenOnTheWallII.GraphConjecture22.conjecture22
#print axioms WrittenOnTheWallII.GraphConjecture26.conjecture26
#print axioms WrittenOnTheWallII.GraphConjecture28.conjecture28
#print axioms WrittenOnTheWallII.GraphConjecture128.conjecture128
#print axioms WrittenOnTheWallII.GraphConjecture193.conjecture193
#print axioms WrittenOnTheWallII.GraphConjecture202.conjecture202
#print axioms WrittenOnTheWallII.GraphConjecture204.conjecture204
#print axioms WrittenOnTheWallII.GraphConjecture212.conjecture212
#print axioms WrittenOnTheWallII.GraphConjecture401a.conjecture401a
