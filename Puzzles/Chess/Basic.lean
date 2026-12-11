module
public import Puzzles.Grid

/-!
# Chess puzzles: Chess Ranger, Solo Chess and Chess Melee

Pieces stand on a chess board (8×8). Clear the board by captures. In every variant

1. every move is a capture: a piece moves to a square held by another piece, which leaves the
   board;
2. pieces move as in chess: a king one square in any direction, a queen along a row, a column
   or a diagonal, a rook along a row or a column, a bishop along a diagonal (queen, rook and
   bishop only over empty squares), a knight two squares in one direction and one in the other
   (jumping), a pawn one square diagonally forward. Forward is up the board (towards rank 8)
   for a white pawn, down (towards rank 1) for a black one. There is no promotion (a pawn on
   the last rank stays a pawn and cannot move), no castling and no en passant: only these
   captures;
3. the goal is to end with one single piece on the board.

The variants add rules:

* **Chess Ranger**: nothing more; any piece may capture any piece, kings included.
* **Solo Chess**: every piece moves at most twice; a king is never captured; the one piece
  left at the end is the king.
* **Chess Melee**: the pieces are white or black; white moves first and the colours take turns
  (white, black, white, …); a piece only captures a piece of the other colour.

In Chess Ranger and Solo Chess the colours of the pieces only give the pawns' forward direction
(the challenges use white pieces only).

The answer is the sequence of captures, `moves` of them (one less than the number of pieces):
`Fin moves → Square × Square`, from where to where.

## Writing a puzzle

`Spec.ofString` reads the variant on the first line (`ranger`, `solo` or `melee`: only its
first letter is read), then the board as 8 lines, rank 8 first, with the squares of files
`a`–`h` at even positions (`2 x`): `K Q R B N P` for a white king, queen, rook, bishop, knight,
pawn, the lower case letters `k q r b n p` for black ones, `.` for an empty square. Anything
after the 8 squares of a line, and any line after the board, is ignored (the challenges write
the rank numbers and the files there).

    def spec : Chess.Spec 2 := .ofString "
      |ranger
      |. . . . . . . . 8
      |. . . . . . . . 7
      |. . . . . . . . 6
      |. . . R . . . . 5
      |. N . . . . . . 4
      |. . P . . . . . 3
      |. . . . . . . . 2
      |. . . . . . . . 1
      |a b c d e f g h
    "

## Writing an answer

`captures` reads one capture per line: the square moved from, `x`, the square moved to
(`b4xd5` moves the piece on `b4` to `d5`, capturing the piece there). Anything after the fifth
character of a line is ignored. The example's only solution: the knight takes the rook, then
the pawn (taking the pawn first, `c3xb4`, leaves the pawn and the rook stuck).

    captures "
      |b4xd5
      |d5xc3
    "
-/

@[expose] public section

namespace Chess

/-- The three variants. -/
inductive Variant
  | ranger
  | solo
  | melee
  deriving DecidableEq

/-- The kinds of pieces. -/
inductive Kind
  | king
  | queen
  | rook
  | bishop
  | knight
  | pawn
  deriving DecidableEq

/-- A piece: its kind, and whether it is white. -/
abbrev Piece := Kind × Bool

/-- A square: its file (`0` for `a`, …, `7` for `h`) and its rank (`0` for rank 1, …, `7` for
rank 8). -/
abbrev Square := Fin 8 × Fin 8

/-- The variant and the starting position, for a puzzle solved in `moves` captures. -/
structure Spec (moves : Nat) where
  variant : Variant
  board : Square → Option Piece

variable {moves : Nat}

/-- A position during play: the piece on each square, with the number of times it has moved. -/
abbrev Board := Square → Option (Piece × Nat)

/-- The starting position: no piece has moved yet. -/
def start (s : Spec moves) : Board := fun q => (s.board q).map (·, 0)

/-- Play the move `m` (from `m.1` to `m.2`): the piece on `m.1`, moved once more, goes to
`m.2`, replacing what was there. -/
def play (b : Board) (m : Square × Square) : Board := fun q =>
  if q = m.2 then (b m.1).map fun (p, n) => (p, n + 1)
  else if q = m.1 then none
  else b q

/-- The position after the first `k` moves of `f`. -/
def after (s : Spec moves) (f : Fin moves → Square × Square) : Nat → Board
  | 0 => start s
  | k + 1 => if h : k < moves then play (after s f k) (f ⟨k, h⟩) else after s f k

/-- The position before move `i` of `f`. -/
def before (s : Spec moves) (f : Fin moves → Square × Square) (i : Fin moves) : Board :=
  after s f i.val

/-- `|a - b|` on natural numbers. -/
def dist (a b : Nat) : Nat := if a ≤ b then b - a else a - b

/-- `x` is strictly between `a` and `b`. -/
def strictlyBetween (a b x : Nat) : Bool := (a < x && x < b) || (b < x && x < a)

/-- Square `q` is strictly between `a` and `b` on the line (row, column or diagonal) joining
them. -/
def onPath (a b q : Square) : Bool :=
  let ax := a.1.val; let ay := a.2.val; let bx := b.1.val; let by_ := b.2.val
  let qx := q.1.val; let qy := q.2.val
  if ay = by_ then qy == ay && strictlyBetween ax bx qx
  else if ax = bx then qx == ax && strictlyBetween ay by_ qy
  else strictlyBetween ax bx qx && strictlyBetween ay by_ qy &&
    dist qx ax == dist qy ay && dist qx bx == dist qy by_

/-- All squares. -/
def squares : List Square :=
  (List.finRange 8).flatMap fun x => (List.finRange 8).map fun y => (x, y)

/-- The squares strictly between `a` and `b` are empty in `b0`. -/
def pathClear (b0 : Board) (a b : Square) : Bool :=
  squares.all fun q => !onPath a b q || (b0 q).isNone

/-- The piece `p` on square `a` can capture on square `b` in position `b0`, moving as in chess
(see the module doc). -/
def canCapture (b0 : Board) (p : Piece) (a b : Square) : Bool :=
  let dx := dist a.1.val b.1.val; let dy := dist a.2.val b.2.val
  let line := (dx == 0 && dy != 0) || (dy == 0 && dx != 0)
  let diag := dx == dy && dx != 0
  match p.1 with
  | .king => max dx dy == 1
  | .queen => (line || diag) && pathClear b0 a b
  | .rook => line && pathClear b0 a b
  | .bishop => diag && pathClear b0 a b
  | .knight => (dx == 1 && dy == 2) || (dx == 2 && dy == 1)
  | .pawn => dx == 1 &&
      (if p.2 then b.2.val == a.2.val + 1 else a.2.val == b.2.val + 1)

/-- The number of pieces on the board. -/
def count (b0 : Board) : Nat := squares.countP fun q => (b0 q).isSome

/-- The rules of the variant `s.variant`, for the captures `f` (see the module doc). -/
def Valid (s : Spec moves) (f : Fin moves → Square × Square) : Prop :=
  -- Every move is a capture: a piece moves to a square held by another piece.
  (∀ i : Fin moves, (before s f i (f i).1).isSome ∧ (before s f i (f i).2).isSome ∧
    (f i).1 ≠ (f i).2) ∧
  -- Pieces move as in chess.
  (∀ i : Fin moves, ((before s f i (f i).1).map fun (p, _) =>
    canCapture (before s f i) p (f i).1 (f i).2).getD false = true) ∧
  -- Solo Chess: a piece moves at most twice, and a king is never captured.
  (s.variant = .solo → ∀ i : Fin moves,
    ((before s f i (f i).1).map (·.2)).getD 0 < 2 ∧
    ((before s f i (f i).2).map (·.1.1)) ≠ some .king) ∧
  -- Chess Melee: white moves first and the colours take turns, and a piece only captures a
  -- piece of the other colour.
  (s.variant = .melee → ∀ i : Fin moves,
    (before s f i (f i).1).map (·.1.2) = some (i.val % 2 == 0) ∧
    (before s f i (f i).2).map (·.1.2) = some (i.val % 2 != 0)) ∧
  -- At the end there is one single piece on the board; in Solo Chess, the king.
  count (after s f moves) = 1 ∧
  (s.variant = .solo → ∀ q, (after s f moves q).isSome →
    (after s f moves q).map (·.1.1) = some .king)

instance (s : Spec moves) : DecidablePred (Valid s) := fun _ => by
  unfold Valid; infer_instance

/-- The chess puzzle `s`. -/
abbrev puzzle (s : Spec moves) : Puzzle where
  Domain := Fin moves
  Image := Square × Square
  domain_finite := inferInstance
  image_finite := inferInstance
  image_decEq := inferInstance
  Instance := Spec moves
  inst := s
  is_valid := Valid s
  is_valid_decidable := inferInstance

/-- The piece drawn as `ch`, if any (see the module doc). -/
def pieceOf? (ch : Char) : Option Piece :=
  let k : Option Kind :=
    match ch.toUpper with
    | 'K' => some .king | 'Q' => some .queen | 'R' => some .rook
    | 'B' => some .bishop | 'N' => some .knight | 'P' => some .pawn
    | _ => none
  k.map (·, ch.isUpper)

/-- The character of a piece. -/
def pieceChar (p : Piece) : Char :=
  let c := match p.1 with
    | .king => 'K' | .queen => 'Q' | .rook => 'R' | .bishop => 'B' | .knight => 'N' | .pawn => 'P'
  if p.2 then c else c.toLower

/-- The variant named by the first letter `ch` (`r`, `s` or `m`; Chess Ranger otherwise). -/
def variantOf (ch : Char) : Variant :=
  if ch = 's' then .solo else if ch = 'm' then .melee else .ranger

/-- The spec drawn in the picture `s` (see the module doc). -/
def Spec.ofString (s : String) : Spec moves :=
  let p := Picture.lines s
  ⟨variantOf (Picture.get p 0 0),
   fun q => pieceOf? (Picture.get p (1 + (7 - q.2.val)) (2 * q.1.val))⟩

/-- The file of a letter `a`–`h`. -/
def fileOf (ch : Char) : Fin 8 := ⟨(ch.toNat - 'a'.toNat) % 8, Nat.mod_lt _ (by decide)⟩

/-- The rank of a digit `1`–`8`. -/
def rankOf (ch : Char) : Fin 8 := ⟨(ch.toNat - '1'.toNat) % 8, Nat.mod_lt _ (by decide)⟩

/-- The captures written in the picture `s`, one per line (see the module doc). The literal
builder of answers. -/
def captures (s : String) : Fin moves → Square × Square :=
  let p := Picture.lines s
  fun i =>
    ((fileOf (Picture.get p i.val 0), rankOf (Picture.get p i.val 1)),
     (fileOf (Picture.get p i.val 3), rankOf (Picture.get p i.val 4)))

/-- The name of a square, like `e4`. -/
def squareName (q : Square) : String :=
  String.ofList [Char.ofNat ('a'.toNat + q.1.val), Char.ofNat ('1'.toNat + q.2.val)]

/-- The captures as a picture (see the module doc). -/
def render (f : Fin moves → Square × Square) : String :=
  "\n".intercalate <| (List.finRange moves).map fun i =>
    squareName (f i).1 ++ "x" ++ squareName (f i).2

instance (s : Spec moves) : Render (puzzle s) := ⟨render⟩

end Chess
