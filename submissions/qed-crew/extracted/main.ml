let to_bits width x =
  List.init width (fun i -> Z.testbit x i)

let m1_hex =
  Z.of_string
    "0x32313039383736353433323130393837\
       36353433323130393837363534333231\
       30393837363534333231303938373635\
       343332313039383736353433323130"

let m1 = to_bits 504 m1_hex

let expected =
  Z.of_string
    "0x486f64c1917879417fef082b3381a4e2\
       11c324f074654c38823a7b76f830ad00\
       fa1fbae42b1285c0352f227524bc9ab1\
       6254288dd6863dccd5b9f54a1ad0541b"

let print_hex name x =
  Printf.printf "%-10s %s\n%!" name (Z.format "%0128x" x)

let () =
  Printf.printf "Message length: %d bits\n" (List.length m1);
  Printf.printf "Computing H512(M1)...\n%!";

  let start = Sys.time () in
  let result = Task.coq_H512 m1 in
  let elapsed = Sys.time () -. start in

  Printf.printf "Result:   %s\n" (Z.format "%0128x" result);
  Printf.printf "Expected: %s\n" (Z.format "%0128x" expected);
  Printf.printf "Time: %.6f seconds\n" elapsed;

  if Z.equal result expected then
    print_endline "PASS"
  else begin
    print_endline "FAIL";
    exit 1
  end
